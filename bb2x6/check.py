"""Checks every line of a certificate file with the checker of ../bbi9/checker (no search, standard library only).

    python check.py 2x6_decided_1829_NONHALT_FAR_unofficial_2026-11-17.tsv
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "bbi9" / "checker"))
import bbi9check  # noqa: E402

accepted, refused = 0, []
with open(sys.argv[1], encoding="utf-8") as f:
    for line in f:
        fields = line.rstrip("\n").split("\t")
        if bbi9check.verify_certificate(fields[0], fields[1:]):
            accepted += 1
        else:
            refused.append(fields[0])
print(f"{accepted} accepted, {len(refused)} refused")
for text in refused:
    print("REFUSED", text)
sys.exit(1 if refused else 0)
