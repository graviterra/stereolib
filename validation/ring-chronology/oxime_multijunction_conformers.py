"""Generate the six multi-junction oxime graphs and label each saved geometry and mirror."""
import json

from oxime_pendant_conformers import sample

SECOND_RING = [(12 + i, 12 + (i + 1) % 6) for i in range(6)]
DECORATIONS = {
    "two-fused": [(7, 10), (8, 12), *SECOND_RING, (13, 16)],
    "fused-bridged": [(7, 10), (8, 12), *SECOND_RING, (13, 18), (18, 16)],
    "two-chords": [(7, 10), (8, 11)],
    "two-bridges": [(7, 12), (12, 10), (8, 13), (13, 11)],
    "fused-and-bridge": [(7, 10), (8, 12), (12, 11)],
    "two-cycles": [(8, 12), *SECOND_RING, (13, 16)],
}


if __name__ == "__main__":
    for name, edges in DECORATIONS.items():
        print(json.dumps(sample(name, edges, 42), separators=(",", ":")))
