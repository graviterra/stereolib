# Ring motion research and reproduction packages

Start with [the 36-class diether result](straight-bond-ring-configurations.md), [the rule for removing side chains](tetrahedral-ring-core.md), or [the classifier for three to seven ring bonds](short-ring-motion-names.md). The first result covers the deposited structures and their mirrors. Bonds stay straight and cannot cross, but may change length and angle. The classification does not predict energy barriers or laboratory interconversion.

## Downloads

| Package | What to use it for |
| --- | --- |
| [Six-vertex graph motion](data/reproduction/six-vertex-ring-motion.zip) | Complete unmarked [six-site motion criterion](six-vertex-subgraphs.md), cage and mirror examples, all 156 graph types, and the independent 28-class certificate. |
| [Straight-bond motions and tetrahedral centres](data/reproduction/straight-bond-ring-configurations.zip) | Current result. Includes the 208-atom path verifier, exact coordinates, viewer, 46-class atlas, menthol controls, seven-edge figure-eight examples, proof sources and pinned Python requirements. |
| [Earlier ring-configuration names](data/reproduction/ring-configuration-names.zip) | The preceding classification, group obstructions, atom correspondences and molecular controls. Use the current package above for the straight-bond result. |
| [Borromean and Brunnian alkene studies](data/reproduction/borromean-alkene.zip) | Earlier studies of linked rings with three or more components, isotope assignments, vibrational spectra and coordinates. Includes the [mutant ring polynomial study](mutant-ring-polynomials.md) and [optical calculations on selected minima](alkene-link-ecd-minima.md). |

Extract each ZIP to its own empty directory. The files and checksums in a package belong together. For the diether study, follow `START-HERE.md` from the extracted root. Open `docs/papers/data/diether-straight-paths/motion.html` locally for the interactive end exchange, and `docs/papers/data/diether-complete-names/atlas.html` to look up the assignments. The all-atom verifier checks every interval between waypoints. Playback is an illustration of that certificate.

## Related results

- [How the diether classes were distinguished](diether-affine-meridians.md) and [how the end exchange was found](saturated-diether-end-exchange.md)
- [Matching registration and ring geometry](registration-and-ring-names.md), [correlated ring stereochemistry](correlated-ring-stereochemistry.md) and [spatial graph recognition](spatial-graph-recognition.md)
- [Borromean alkene configurations](borromean-alkene-configurations.md), [Brunnian chains](brunnian-alkene-chains.md) and [the saturated diether](saturated-diether-topology.md)
- [Seven-edge polygon motion](heptagon-motion.md) and [the effect of conformal transformations on straight bonds](conformal-straight-bond-motion.md)
- [Isotope pairing in a four-path cage](balanced-cage-isotope-pairing.md)
