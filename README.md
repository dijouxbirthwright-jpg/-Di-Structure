# Di-Structure

Web service wrapping the RC Studio design engine (reinforced concrete) - runs headless, standard library only.

- `app.py` - HTTP service (`GET /health`, `POST /rc/typical`, `POST /rc/design`, `POST /rc/report`)
- `rc_studio.py` - RC Studio (desktop app and design engine)
- `steel_frame_analyser.py` - portal-frame analyser (desktop app; not yet exposed over HTTP)

Render: Web Service, Python, build command `pip install -r requirements.txt`, start command `python app.py`.

Design output is a checking aid; verify against the adopted code before issue.
