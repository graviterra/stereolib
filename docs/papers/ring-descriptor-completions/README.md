# One fixed ring carbon, five descriptor outcomes

The [five-membered example and counting proof](../five-descriptors-at-one-ring-carbon.md) show how one fixed tetrahedral frame can receive R, S, r, s, or no descriptor. Only three other local hands vary. For homogeneous CHCl rings we derive the exact multiplicity of each outcome at every size. These are counts on indexed sites, independent of conformer populations.

The [complete calculation for saturated carbon rings with branched side chains](../branched-cycloalkane-stereo.md) covers arbitrary finite depth when each off-ring carbon has two constitutionally identical outward child trees. The [partial-geometry extension](../partial-branched-ring-stereo.md) computes per-site counts for incomplete inputs by solving binary linear equations. The counts are exact marginals. They do not make the choices at different sites independent. A separate [simple-substituent reader](../substituted-ring-priority.md) also allows amino, hydroxy and sulfanyl groups within its nine-group alphabet.

The [fixed cyclopropane construction](../carbon-ring-closure/remote-cyclopropyl.md) gives exactly k reversals, no new centres and arbitrarily many bonds between every stereocentre and the edit. Fable's linear-size variant gives exactly k reversals and k−1 unchanged sites. The [carbon bounds](../carbon-ring-closure/carbon-minimum.md), [dense constructions](../carbon-ring-closure/dense-family.md) and [exhaustive minimum census](../carbon-ring-closure/low-excess.md) address a different question in which the old sites may lie on the new ring.

## Reproduction

Use Python 3.11 with RDKit 2025.09.6 and leave assertions enabled. From the repository root run

```sh
python validation/ring-chronology/check_five_ring_descriptors.py
python validation/ring-chronology/check_partial_branched_ring_stereo.py
python validation/ring-chronology/check_branched_cycloalkane_stereo.py
python validation/ring-chronology/check_substituted_ring_priority.py
python validation/ring-chronology/check_remote_cyclopropyl_closure.py
python validation/ring-chronology/check_linear_cyclopropyl_closure.py
python validation/ring-chronology/check_remote_alcohol_names.py
python validation/ring-chronology/check_dense_carbon_closure.py
python validation/ring-chronology/check_low_excess_closure.py --max-k 14
```

The last command needs only the Python standard library. The alcohol checker accepts an optional pinned OPSIN 2.10.0 jar for live parsing. The results are proofs in prose with independent computational checks where indicated. They do not establish universal ring nomenclature or formal Lean certification.
