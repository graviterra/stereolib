# The 46 configurations of the deposited three-ring diether

[Browse the mirror partners](atlas.html) or [download all 96 assignments as a table](registrations.tsv). Each input is one of the [48 MMFF structures](../diether-hydrogenation/mmff-stereo-orbits.sdf.gz) or its reflection. The rows give the input family and R/S word, whether it was reflected, the two parts of its research identifier, its mirror identifier and its conventional Standard InChIKey.

The spatial state and the four-letter local word together identify a class. In the positive family a finite-group count selects the end to read first. In the unlink and both negative families an end exchange is possible, so the identifier uses the lexicographically smaller word from the two ends. The suffixes 100 and 0 on the negative family distinguish the two hands by the measured affine group count. In particular, negative/100 RRRR and negative/0 RRRR have the same four descriptors but distinct embeddings. Their respective mirror partners have the opposite four descriptors.

The 48 originals occupy 36 classes. Including mirrors gives ten classes in each negative hand, sixteen positive classes and ten unlinked classes. Six are self-mirror, and each of the other forty has a distinct mirror partner. These are exact counts for the stated packet under proper ambient equivalence with local stereo markings. The same fingerprint on an unfamiliar geometry does not establish membership in this packet.

[Proofs of equivalence](../../saturated-diether-end-exchange.md) · [Proofs of distinction](../../diether-affine-meridians.md) · [Definition and limits](../../registration-and-ring-names.md)

With RDKit and NumPy installed, replay the assignments from the repository root. The script recomputes the table, including molecular renumbering controls, and compares it byte for byte with the deposited copy.

```sh
python validation/ring-chronology/check_diether_complete_names.py
```
