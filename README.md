# سرو | Sarv Word Studio

سرو متن، فرمول، شماتیک و نمودار را به سند Word تبدیل می‌کند.

```sh
python -m pip install -r requirements.txt
python app.py
```

در GitHub Codespaces و لینوکس بدون نمایشگر، `python app.py` رابط مرورگری را روی پورت `8765` راه می‌اندازد. در Codespaces، پورت `8765` را از تب **Ports** با **Open in Browser** باز کنید. برای انتخاب حالت مرورگر روی دسکتاپ هم می‌توانید `python app.py --browser` را اجرا کنید.

برای اجرای دسکتاپ در لینوکس، PyWebView به GTK و WebKitGTK یا [بک‌اند Qt](https://pywebview.flowrl.com/guide/installation.html) نیاز دارد. در ویندوز، PyWebView می‌تواند از Microsoft Edge WebView2 استفاده کند.

از **المان‌های آماده** قالب مدار را وارد کنید. دکمهٔ **نمایش شکل** خروجی همان بلوک را در پیش‌نمایش می‌سازد. **ساخت فایل Word** تمام بلوک‌های سند را پردازش می‌کند. برای امتحان چند قالب، متن [سند نمونه](examples/circuit-lab.md) را در ویرایشگر بچسبانید. توضیح ورودی‌ها در [راهنمای مدار](CIRCUITS.fa.md) آمده است.

```sh
python -m unittest discover -s tests -v
```
