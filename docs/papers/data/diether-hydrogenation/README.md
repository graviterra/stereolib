# Saturated diether models

The [report](../../saturated-diether-topology.md) explains the two matched local configurations and the geometric meaning of the signs. `negative`, `positive` and `unlink` identify the [deposited E,E parent geometries](../alkene-triple-link/). `rrrr` and `rsrs` give the new carbon configurations in the one-based input atom order 19, 33, 43, 57.

Each model has an SDF with hydrogens, final full-precision xTB XYZ, final Wiberg bond-order output, compressed optimization log and `.start.xyz` from MMFF94. `SHA256SUMS` covers those files. For each start the generator applied successively weaker positional restraints to the 72 heavy atoms, then completed an unrestrained MMFF94 minimization. The subsequent GFN2-xTB optimization used no restraints.

The [standalone replay](../../../../validation/ring-chronology/check_diether_hydrogenation.py) needs NumPy and RDKit. It does not launch further optimizations. Its `--prepare DIR` option regenerates the six MMFF94 start geometries. To repeat a quantum optimization in an individual start directory, use xTB 6.7.1 with `xtb start.xyz --gfn 2 --opt tight --parallel 1`. The deposited runs used one OpenMP and one BLAS thread. No vibrational calculation was performed.

The [48-record saturated stereoisomer packet](mmff-stereo-orbits.sdf.gz) contains the final MMFF94 carbon, oxygen and explicit hydrogen coordinates for all 16 ordered face assignments on each parent, archived as six-decimal V3000 records. This packet has its own digest in `MMFF-SHA256SUMS`. The [orbit replay](../../../../validation/ring-chronology/check_diether_stereo_orbits.py) validates the packet. To regenerate it, pass `--regenerate NEW_FILE.sdf.gz` with a new destination name.
