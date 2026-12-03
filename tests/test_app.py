import os
import tempfile
import threading
import time
import unittest
from types import SimpleNamespace
from pathlib import Path
from unittest.mock import ANY, MagicMock, patch
from zipfile import ZipFile

import app
import word_engine


class StartupChecks(unittest.TestCase):
    def test_headless_linux_starts_browser_without_pywebview(self):
        with (
            patch.object(app.sys, "platform", "linux"),
            patch.dict(os.environ, {"DISPLAY": "", "WAYLAND_DISPLAY": ""}),
            patch.object(app, "_HAS_WEBVIEW", False),
            patch("preview_server.main") as serve_browser,
        ):
            app.main()
        serve_browser.assert_called_once_with(api=ANY, html=app.HTML_UI, host="127.0.0.1")
        self.assertIsInstance(serve_browser.call_args.kwargs["api"], app.ApiCore)

    def test_explicit_browser_mode_works_with_graphical_display(self):
        with (
            patch.object(app.sys, "platform", "linux"),
            patch.dict(os.environ, {"DISPLAY": ":0", "WAYLAND_DISPLAY": ""}),
            patch.object(app, "webview", MagicMock()) as desktop,
            patch("preview_server.main") as serve_browser,
        ):
            app.main(browser=True)
        serve_browser.assert_called_once()
        desktop.create_window.assert_not_called()

    def test_wayland_desktop_uses_pywebview_by_default(self):
        with (
            patch.object(app.sys, "platform", "linux"),
            patch.dict(os.environ, {"DISPLAY": "", "WAYLAND_DISPLAY": "wayland-0"}),
            patch.object(app, "_HAS_WEBVIEW", True),
            patch.object(app, "webview", MagicMock()) as desktop,
            patch("preview_server.main") as serve_browser,
        ):
            app.main()
        desktop.create_window.assert_called_once()
        desktop.start.assert_called_once_with(debug=False)
        serve_browser.assert_not_called()


class BackendChecks(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        self.api = app.ApiCore()

    def generate(self, filename="آزمایش", **extra):
        r = self.api.start_generation(dict(folder=str(self.folder), filename=filename,
                                           content="# عنوان\n\nمتن فارسی", overwrite=False) | extra)
        self.assertTrue(r["started"], r)
        for _ in range(500):
            snap = self.api.poll_generation(r["task_id"])
            if snap["state"] == "done":
                return snap["result"]
            time.sleep(.01)
        self.fail("Generation timed out")

    def test_api_generates_valid_docx(self):
        result = self.generate()
        self.assertTrue(result["success"], result)
        with ZipFile(result["filepath"]) as z:
            self.assertIsNone(z.testzip())
            self.assertIn("متن فارسی", z.read("word/document.xml").decode())
        with patch.object(app.sys, "platform", "linux"), patch.object(app.subprocess, "Popen") as opener:
            opener.return_value.wait.return_value = 0
            self.assertTrue(self.api.open_file(result["filepath"])["success"])
            opener.assert_called_once()
            other = self.folder / "other.docx"
            other.touch()
            self.assertFalse(self.api.open_file(str(other))["success"])

    def test_completed_results_remain_available_after_new_generation(self):
        first = self.api.start_generation({"content": "first", "folder": str(self.folder), "filename": "first"})
        for _ in range(500):
            if self.api.poll_generation(first["task_id"])["state"] == "done":
                break
            time.sleep(.01)
        self.assertTrue(self.generate("second")["success"])
        self.assertEqual(self.api.poll_generation(first["task_id"])["state"], "done")

    def test_existing_file_requires_permission(self):
        destination = self.folder / "output.docx"
        destination.write_bytes(b"keep")
        result = self.generate("output")
        self.assertTrue(result["needs_confirmation"], result)
        self.assertEqual(destination.read_bytes(), b"keep")
        self.assertTrue(self.generate("output", overwrite=True)["success"])

    @unittest.skipIf(os.name == "nt", "Windows uses no-replace rename instead of a hard link")
    def test_file_created_at_publication_is_preserved(self):
        real_link = os.link

        def collide(source, target):
            Path(target).write_bytes(b"concurrent write")
            real_link(source, target)

        with patch.object(word_engine.os, "link", side_effect=collide):
            result = self.generate("race")
        self.assertTrue(result["needs_confirmation"], result)
        self.assertEqual((self.folder / "race.docx").read_bytes(), b"concurrent write")
        self.assertEqual(list(self.folder.glob("*.tmp")), [])

    def test_normalizes_path_and_rejects_nonfiles(self):
        with patch.dict(os.environ, {"HOME": str(self.folder), "USERPROFILE": str(self.folder)}):
            self.assertTrue(self.api.check_target("  ~/  ", "نام")["valid"])
            self.assertTrue(self.generate(folder="  ~/  ")["success"])
        (self.folder / "directory.docx").mkdir()
        self.assertFalse(self.api.check_target(str(self.folder), "directory")["valid"])
        self.assertFalse(self.generate("directory")["success"])

    def test_symlink_is_not_a_valid_target(self):
        try:
            (self.folder / "linked.docx").symlink_to(self.folder / "missing")
        except OSError as error:
            self.skipTest(f"Symlinks unavailable: {error}")
        self.assertFalse(self.api.check_target(str(self.folder), "linked")["valid"])
        self.assertFalse(self.generate("linked")["success"])

    def test_desktop_folder_dialog_supports_current_and_legacy_pywebview(self):
        class Window:
            def create_file_dialog(self, kind):
                self.dialog_kind = kind
                return (str(test_folder),)

        test_folder = self.folder
        modern = SimpleNamespace(FileDialog=SimpleNamespace(FOLDER=1))
        legacy = SimpleNamespace(FOLDER_DIALOG=2)
        for webview_module, expected in ((modern, 1), (legacy, 2)):
            with (
                self.subTest(dialog=expected),
                patch.object(app, "webview", webview_module),
                patch.object(app, "_HAS_WEBVIEW", True),
            ):
                window = Window()
                result = app.Api(window).select_output_folder()
                self.assertTrue(result["success"], result)
                self.assertEqual(window.dialog_kind, expected)

    def test_unicode_filename_fits_target_and_temp_file(self):
        for name in ("ض" * 120, "🙂" * 120):
            result = self.generate(name)
            self.assertTrue(result["success"], result)
            self.assertLessEqual(len(Path(result["filepath"]).name.encode()), 255)
        self.assertTrue(result["warnings"])

    def test_invalid_params_and_thread_start_failure_allow_retry(self):
        self.assertFalse(self.api.start_generation("bad")["started"])
        self.assertFalse(self.api.start_generation({"content": []})["started"])
        self.assertFalse(self.api.start_generation({"content": "ok", "overwrite": "false"})["started"])
        with patch.object(threading.Thread, "start", side_effect=RuntimeError("test")):
            self.assertFalse(self.api.start_generation({"content": "ok"})["started"])
        self.assertTrue(self.generate()["success"])

    def test_concurrent_requests_cannot_start_second_worker(self):
        entered = threading.Event()
        release = threading.Event()

        def mock_worker(*args, **kwargs):
            entered.set()
            release.wait(5)
            return {"success": False}

        with patch.object(app, "build_word_document", side_effect=mock_worker):
            params = {"content": "ok", "folder": str(self.folder)}
            first = self.api.start_generation(params)
            self.assertTrue(first["started"])
            self.assertTrue(entered.wait(5))
            try:
                self.assertFalse(self.api.start_generation(params)["started"])
            finally:
                release.set()
                for _ in range(500):
                    if self.api.poll_generation(first["task_id"])["state"] == "done":
                        break
                    time.sleep(.01)

    def test_preview_cache_does_not_store_fallback_or_large_result(self):
        good = {"html": "<p>healthy</p>"}
        with patch.object(word_engine, "render_preview_html", side_effect=[{"success": False}, good, good]) as render:
            self.assertTrue(self.api.render_preview("hello")["fallback"])
            self.assertEqual(self.api.render_preview("hello")["html"], good["html"])
            self.assertEqual(self.api.render_preview("hello")["html"], good["html"])
            self.api.render_preview("hello", force=True)
            self.assertEqual(render.call_count, 3)
        with patch.object(word_engine, "render_preview_html", return_value={"html": "x"*600_000}) as render:
            self.api.render_preview("large")
            self.api.render_preview("large")
            self.assertEqual(render.call_count, 2)

    def test_preview_math_code_and_numbered_lists(self):
        markup = self.api.render_preview(r"\(\frac{x^2}{y}\)" + "\n\n\x60$x$\x60\n\n۳. سوم")["html"]
        self.assertIn(r'data-tex="\frac{x^2}{y}"', markup)
        self.assertIn('<code class="inline-code" dir="ltr">$x$</code>', markup)
        self.assertIn('start="3"', markup)
        markup = app._fallback_preview_html("\\[\nx^2\n\\]\nبعد")
        self.assertIn('data-line-end="3"', markup)
        self.assertIn('data-line="4"', markup)
        self.assertNotIn("<script>", app._fallback_preview_html("<script>bad</script>"))

    def test_font_errors_are_neutral(self):
        self.assertEqual(self.api.check_fonts(5), [])
        with patch.object(app, "check_fonts", side_effect=RuntimeError("test")):
            self.assertEqual(self.api.check_fonts("Test"), [{"name": "Test", "installed": None}])


if __name__ == "__main__":
    unittest.main(verbosity=2)
