"""Generate one portable HTML with no external code."""
from pathlib import Path
ROOT = Path(__file__).resolve().parent


def render():
    def read(name):
        return (ROOT / name).read_text(encoding="utf-8")
    page = read("layout.html")
    for marker, filename in [("STYLE", "style.css"), ("ENGINE", "engine.js"),
                             ("SPACES", "spaces.json"), ("CLIENT", "app.js")]:
        page = page.replace("/*" + marker + "*/", read(filename))
    return page


if __name__ == "__main__":
    (ROOT / "MDA-Studio.html").write_text(render(), encoding="utf-8")
