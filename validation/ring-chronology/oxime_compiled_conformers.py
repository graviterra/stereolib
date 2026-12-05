"""Generate alternate poses of the two largest saved multi-junction oximes."""
import json

from oxime_multijunction_conformers import DECORATIONS, sample


if __name__ == "__main__":
    for name in ("two-fused", "fused-bridged"):
        print(json.dumps(sample(name, DECORATIONS[name], 117), separators=(",", ":")))
