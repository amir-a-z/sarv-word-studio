import html
import re
from functools import lru_cache
from pathlib import Path
from typing import Dict, List, Literal
from dataclasses import dataclass
from lxml import etree
import latex2mathml.converter

M_NS = "http://schemas.openxmlformats.org/officeDocument/2006/math"

@dataclass
class MathSegment:
    kind: Literal["text", "inline", "display"]
    content: str

class MathEngine:
    def __init__(self):
        self._xslt = None
        base = Path(__file__).resolve().parent
        for cand in (base / "MML2OMML.XSL", base / "resources" / "MML2OMML.XSL"):
            if cand.is_file():
                try:
                    parser = etree.XMLParser(resolve_entities=False, no_network=True, recover=True)
                    self._xslt = etree.XSLT(etree.parse(str(cand), parser))
                    break
                except Exception:
                    pass

        # رجکس بسیار قدرتمند برای شناسایی تمام حالت‌های فرمول نویسی ریاضی و فیزیک
        self.token_regex = re.compile(
            r"(\$\$[\s\S]+?\$\$|"
            r"\\\[[\s\S]+?\\\]|"
            r"\\\([\s\S]+?\\\)|"
            r"\\begin\{(?P<env>align\*?|aligned|equation\*?|gather\*?|cases|pmatrix|bmatrix|vmatrix|matrix|array|smallmatrix)\}[\s\S]*?\\end\{(?P=env)\}|"
            r"(?<!\\|\$)\$(?!\$)(?:\\.|[^\$\\\n])+?(?<!\\)\$)"
        )

    @staticmethod
    def clean_latex(formula: str) -> str:
        s = html.unescape(formula.strip())
        
        # حذف لبه‌های فرمول
        if s.startswith("$$") and s.endswith("$$"):
            s = s[2:-2].strip()
        elif (s.startswith(r"\[") and s.endswith(r"\]")) or (s.startswith(r"\(") and s.endswith(r"\)")):
            s = s[2:-2].strip()
        elif s.startswith("$") and s.endswith("$"):
            s = s[1:-1].strip()

        # استانداردسازی ماکروها و دستورات فیزیک و ریاضی
        s = s.replace(r"\dfrac", r"\frac").replace(r"\tfrac", r"\frac").replace(r"\sfrac", r"\frac")
        s = re.sub(r"\\(?:bm|boldsymbol)\b", r"\\mathbf", s)
        s = re.sub(r"\\dv\{([^{}]+)\}\{([^{}]+)\}", r"\\frac{\\mathrm{d}\1}{\\mathrm{d}\2}", s)
        s = re.sub(r"\\pdv\{([^{}]+)\}\{([^{}]+)\}", r"\\frac{\\partial \1}{\\partial \2}", s)
        s = re.sub(r"\\ket\{([^{}]+)\}", r"\\left| \1 \\right\\rangle", s)
        s = re.sub(r"\\bra\{([^{}]+)\}", r"\\left\\langle \1 \\right|", s)
        s = re.sub(r"\\abs\{([^{}]+)\}", r"\\left| \1 \\right|", s)
        s = re.sub(r"\\norm\{([^{}]+)\}", r"\\left\\| \1 \\right\\|", s)
        
        # تبدیل محیط‌های چندخطی به ماتریس برای رندر بی‌نقص در ورد
        s = re.sub(r"\\begin\{(align\*?|aligned|gather\*?|split|eqnarray\*?)\}", r"\\begin{matrix}", s)
        s = re.sub(r"\\end\{(align\*?|aligned|gather\*?|split|eqnarray\*?)\}", r"\\end{matrix}", s)
        s = re.sub(r"\\label\{[^{}]*\}", "", s)
        s = re.sub(r"\\tag(\*)?\{([^{}]*)\}",
                   lambda m: r"\quad\text{" + (m[2] if m[1] else f"({m[2]})") + "}", s)

        # بالانس کردن خودکار ترازهای left و right
        lefts = len(re.findall(r"\\left\b", s))
        rights = len(re.findall(r"\\right\b", s))
        if lefts > rights:
            s += r" \right." * (lefts - rights)
        elif rights > lefts:
            s = (r"\left. " * (rights - lefts)) + s

        return s

    @staticmethod
    @lru_cache(maxsize=256)
    def latex_to_mathml(raw_latex: str) -> str:
        clean = MathEngine.clean_latex(raw_latex)
        if not clean:
            raise ValueError("Empty formula")

        ph_map: Dict[str, str] = {}
        def shield_persian(m):
            key = f"PTX{len(ph_map)}Z"
            ph_map[key] = m.group(0)
            return key

        # محافظت از کلمات فارسی داخل فرمول
        protected = re.sub(r"[\u0600-\u06FF]+(?:\s+[\u0600-\u06FF0-9]+)*", shield_persian, clean)

        try:
            mathml_str = latex2mathml.converter.convert(protected)
        except Exception:
            mathml_str = latex2mathml.converter.convert(clean)

        for k, v in ph_map.items():
            mathml_str = mathml_str.replace(k, v)
        return mathml_str

    @lru_cache(maxsize=2048)
    def latex_to_omml(self, raw_latex: str) -> str:
        mathml_str = self.latex_to_mathml(raw_latex)

        if self._xslt is not None:
            try:
                from PIL import ImageColor

                mml_tree = etree.fromstring(mathml_str.encode("utf-8"))
                for node in mml_tree.xpath(".//*[@mathcolor]"):
                    try:
                        rgb = ImageColor.getcolor(node.get("mathcolor"), "RGB")
                        node.set("mathcolor", "%02X%02X%02X" % rgb)
                    except ValueError:
                        node.attrib.pop("mathcolor", None)
                omml_tree = self._xslt(mml_tree)
                root = omml_tree.getroot()
                if root is not None:
                    return etree.tostring(root, encoding="unicode")
            except Exception:
                pass

        import mathml2omml
        omml_str = mathml2omml.convert(mathml_str)
        return omml_str.replace("<m:oMath>", f'<m:oMath xmlns:m="{M_NS}">', 1)

    def tokenize_line(self, line: str) -> List[MathSegment]:
        segments: List[MathSegment] = []
        last_idx = 0
        for m in self.token_regex.finditer(line):
            if m.start() > last_idx:
                segments.append(MathSegment("text", line[last_idx:m.start()]))
            token = m.group(0)
            env = m.group("env")
            is_disp = (
                token.startswith("$$")
                or token.startswith(r"\[")
                or (env in {"align", "align*", "equation", "equation*", "gather", "gather*"})
            )
            segments.append(MathSegment("display" if is_disp else "inline", token))
            last_idx = m.end()
        if last_idx < len(line):
            segments.append(MathSegment("text", line[last_idx:]))
        return segments
