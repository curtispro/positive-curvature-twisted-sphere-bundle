"""Detect accidental statement, toolchain and rules drift before invoking Lean."""
from pathlib import Path
import hashlib
import json
import re
import sys
root = Path(__file__).resolve().parents[1]
frozen = {
    "checks/KernelReplay.lean": "1363d1317cca5768702ce09027e863f276a09a91f9eddde11c043d2f3d41e2e8",
    "Verification.lean": "d6f41a18393881b91538bd0a71ce5432d7d3b2e8cfa6ce2e04b8fd679db84d1b",
    "checks/Vacuity.lean": "a0a63192a5b4d1b18d9395b89aceadf62b6de50cc53fec76738fd7c00c289e51",
    "checks/Bridge.lean": "00f5eebef105a03fc65194806d8571c010c3d32fdcadcc5a1d98b913a2d43adb",
    "checks/expected.in": "d914d16b89ff4bd0a5130d5dbaf3c094c2de9227d45335c8efbdf9061648e69a",
    "checks/union.in": "25956e128323c5084accde66bd813d61cf02e99efc70363ed24977987706e67b",
    "Twisted/Target.lean": "7d414b04334303ffbdfc079df7e36c9cb0e79b9a423b16d2ca695ab1e70dc2a5",
    "Twisted/Standard.lean": "5675fceffe4ccd75d55f131f390c0b0a78cf9a3994cb57d2c866c5112a56a5f4",
    "checks/axioms.in": "a05671360bc16254bf01f8ebcfcb42657bb5b6a5dc67c99aa458667d60a054f2",
    "lean-toolchain": "42779d67b81608af8a12aa4328d2ab47ca201925b3b2bd68369587b5340bb434",
    "lakefile.toml": "919bf848cfa3c9caccbf60f8ce8be4198e43b34a14812ce78ab59b4d0eea629c",
}
for f, wanted in frozen.items():
    content = (root/f).read_bytes().replace(b"\r\n",b"\n")
    if hashlib.sha256(content).hexdigest() != wanted:
        sys.exit("Review change to frozen comparison file " + f)
manifest = json.loads((root/"lake-manifest.json").read_text())
revs = {p['name']:p['rev'] for p in manifest["packages"]}
locked = {
    "mathlib": "f897ebcf72cd16f89ab4577d0c826cd14afaafc7",
    "plausible": "dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805",
    "LeanSearchClient": "99657ad92e23804e279f77ea6dbdeebaa1317b98",
    "importGraph": "d768126816be17600904726ca7976b185786e6b9",
    "proofwidgets": "556caed0eadb7901e068131d1be208dd907d07a2",
    "aesop": "725ac8cd67acd70a7beaf47c3725e23484c1ef50",
    "Qq": "dea6a3361fa36d5a13f87333dc506ada582e025c",
    "batteries": "8da40b72fece29b7d3fe3d768bac4c8910ce9bee",
    "Cli": "91c18fa62838ad0ab7384c03c9684d99d306e1da"
}
if revs != locked or len(revs) != len(manifest["packages"]):
    sys.exit("Unexpected dependency versions")
if (root/"checks/expected.in").read_bytes() not in (root/"Verification.lean").read_bytes():
    sys.exit("Missing reference statements")
sources = list(root.glob("*.lean")) + list((root/"Twisted").rglob("*.lean"))
sources += [root/"checks/Bridge.lean", root/"checks/Vacuity.lean"]
for p in sorted(sources):
    code = re.sub(r"/-.*?-/", "", p.read_text(encoding="utf-8"), flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    code = re.sub(r"^#print axioms [\w.]+$", "", code, flags=re.M)
    if re.search(r"\b(?:sorry|admit|axiom|axioms|native_decide|sorryAx|unsafe|implemented_by|extern|opaque|run_cmd|run_tac|partial)\b",code):
        sys.exit("Unreviewed declaration or tactic in " + str(p.relative_to(root)))
print("Frozen statements, check files and version pins match. No flagged source token.")
