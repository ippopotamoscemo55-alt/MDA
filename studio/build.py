"""One standalone offline document. No data loaded from the network."""
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
embedded = runpy.run_path(str(ROOT / "atlas.py"))["embedded"]


def render():
    def read(name):
        return (ROOT / name).read_text(encoding="utf-8")
    page = read("layout.html")
    for marker, files in [("STYLE", ["style.css","network.css","start.css"]),
                          ("NETWORK",["network.html","start.html"]),
                          ("ENGINE",["engine.js","checker.js","research.js","certificate.js"]),
                          ("SPACES",["spaces.json"]),
                          ("CLIENT",["cofinite.js","general.js","gap.js","app.js","start.js","network.js"])]:
        page = page.replace("/*" + marker + "*/", "\n".join(map(read, files)))
    import json
    formal = {name:read("lean/"+name+".lean") for name in ("Separation","Sierpinski","Cofinite","Core","General","Masks","Families","Encoding","Extensional","Transfer","Sample","Decision","MoveProof","FiniteGap")}
    audit = json.loads(read("lean/audit.json"))
    runpy.run_path(str(ROOT/"lean/check.py"))["verify_receipts"](audit)
    formal["corpus"] = json.loads(read("corpus.json"))
    formal["archive"] = json.loads(read("examples/rete-92.json"))
    formal['hashes'] = sorted({item['sha256'] for item in audit['checks']})
    formal['version'] = audit['version']
    sample = json.loads(read("examples/campagna-T1.json"))
    sample["runs"] = [{k:job[k] for k in ("id","config","created")} for job in sample["runs"]]
    formal['reference'] = sample
    page = page.replace("/*FORMAL*/", json.dumps(formal,ensure_ascii=True).replace("<",r"\u003c"))
    return page.replace("/*SNAPSHOT*/", embedded(ROOT.parent/"database"/"mda.db"))


if __name__ == "__main__":
    (ROOT / "MDA-Studio.html").write_text(render(), encoding="utf-8")
