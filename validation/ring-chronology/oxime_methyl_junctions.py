"""Methylate seven individual sites on the saved two-chord and two-bridge cages."""
import json

from oxime_multijunction_conformers import DECORATIONS, sample


if __name__ == "__main__":
    for core, prefix, sites, methyl in [
        ("two-chords", "chords", (7, 8, 9), 12),
        ("two-bridges", "bridges", (7, 8, 9, 12), 14),
    ]:
        for site in sites:
            edges = [*DECORATIONS[core], (site, methyl)]
            print(json.dumps(sample(f"{prefix}-Me{site}", edges, 42), separators=(",", ":")))
