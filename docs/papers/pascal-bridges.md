# Robert A. Pascal Jr. and the common geometry of bridged rings

[Princeton's faculty history](https://dof.princeton.edu/people/robert-anthony-pascal-jr) records Pascal's move to Tulane in 2009. [Tulane's faculty profile](https://sse.tulane.edu/chem/faculty/robert-pascal) describes his work on strained aromatic molecules and crystal engineering. The subject here is his group's experimental work on cyclophanes. The fixed-projection hydrocarbon in the [ring-overlap study](../research-notes/packages/README.md) is our synthetic test case.

## The important distinction

The arms define a local geometry. The distant deck tells us which way is inward. Those are separate pieces of information. In one Princeton refinement, the signed volume of the phosphorus relative to its three arm carbons changes sign between entries assigned the *same* inward configuration. The sign relative to the basal ring is stable. This is a concrete reason to store the shared reference alongside the local orientation. It does not imply that the molecule physically inverted.

[Section 7 of the research note](../research-notes/overlap-note.pdf) defines the signed ratio, states its affine invariance and gives the measurements. The test is conditional on an explicit choice of arm triangle and opposing reference. It can fail as a description of an interior if a structure has no such reference or if the reference crosses the triangle plane. A cage with folded paths can require additional evidence.

## Five papers and four coordinate replays

1. **Inward phosphorus versus outward sulfide.** [Chen, Baldridge, Ho and Pascal, JACS 1999](https://doi.org/10.1021/ja993503h). The structures determined were **1** and **4**, chemically distinct. The out-phosphine **2** was not directly observed. We transcribed the unprimed and split coordinate sets in [Table 2, S9–S10](https://doi.org/10.1021/ja993503h.s001) and the sulfide [Table 2, S41](https://doi.org/10.1021/ja993503h.s002). Tables 3 on S11 and S42 establish the three phosphorus neighbors. For the split positions, P(1′), C(11′) and C(20′) are shared. Use either C(29′) and C(1′) through C(6′), or C(29″) and C(1″) through C(6″). The signs survive every arm permutation and simultaneous reversal of the reference frame. The script tests the determinant signs on all corners of a user-independent, deliberately wide box of ±54 printed units per fractional coordinate. This is a deterministic sensitivity check. Split-site alternatives are not separate crystals.
2. **Three links to a basal benzene ring.** [Song, Ho and Pascal, JACS 2005](https://doi.org/10.1021/ja0529384). In [compound 10](https://doi.org/10.1021/ja0529384.s002) the threefold axis passes through the methyl and bridgehead carbons. The basal centroid has fractional height equal to the mean of C1 and C2. The bridgehead plane uses the three symmetry copies of C6. The axis runs along the cell's c direction. Both independent molecules reproduce the authors' methyl carbon to centroid distances of 2.90 and 2.87 Å. A centroid distance is not an atom-to-atom distance.
3. **Carbonyl orientation.** [Qin, Mague and Pascal, Organic Letters 2010](https://doi.org/10.1021/ol9028572). In [3](https://doi.org/10.1021/ol9028572.s003) take C8, O1 and C17–C22. In [4](https://doi.org/10.1021/ol9028572.s004) take C8, O3 and C10–C12 with symmetry mates (−x, y, 1.5−z). Transform the monoclinic coordinates to Cartesian positions. From carbonyl C the angle between O and the basal centroid changes from 87.99° to 0° across the two compounds. The C=O lengths from the deposited central values differ by only about 0.004 Å. No statistical significance is implied by that small difference. The contacts and orientations are properties of the reported structures.
4. **Two inward bridgeheads.** [Xiao, Mague and Pascal, Organic Letters 2018](https://doi.org/10.1021/acs.orglett.8b00773). For molecule **2**, [S15–S36](https://doi.org/10.1021/acs.orglett.8b00773.s001) provide eleven calculated geometries. The opposing bridgeheads are centers 1 and 4, their three arm carbons 54/62/72 and 14/22/32. The two inward axial substituent atoms are H2 and methyl carbon 3. One calculation reverses the printed axis. All eleven have both ratios positive. These geometries share a threefold constraint and are not eleven experimental refinements.
5. **The strongest remaining control.** [Xiao, Mague and Pascal, European Journal of Organic Chemistry 2018](https://doi.org/10.1002/ejoc.201801106) report two configurations of one phosphaphane constitution. Their [author manuscript](https://www.researchgate.net/publication/327634876_Multiple_Isomers_of_a_Small_Strained_Phosphaphane) identifies [CCDC 1853272](https://doi.org/10.5517/ccdc.csd.cc206gzp) as **1** and [CCDC 1853273](https://doi.org/10.5517/ccdc.csd.cc206h0r) as **2**. Both conformations of **2** must be kept. A prospective test would take the three arm neighbors at P and methine C and use the opposite bridgehead as reference. Test the ordered sign pair against the published in,in and in,out assignments, with the two conformations of **2** scored separately. The deposits were identified, but this coordinate test was not performed. [CCDC's access procedure](https://support.ccdc.cam.ac.uk/support/solutions/articles/103000306188-how-do-i-download-cifs-from-the-access-structures-service-) requires verification and acceptance of conditions.

## Reproduce the measurements

Run from the repository or unzipped package root. Only the first calculation works directly from the printed-coordinate transcription. The full replay requires Poppler's pdftotext and the six public supporting files. The checker verifies the SHA-256 of every input against the original bytes. Use an empty work directory for downloads. Do not unpack the MacBinary wrapper of the Song CIF. The script reads its data fork.

```sh
v=validation/ring-chronology
python3 -B "$v/check_ring_pascal.py"
mkdir -p tmp
src=$(mktemp -d tmp/pascal.XXXXXX)
while read -r id name
do
  curl -fsSL "https://ndownloader.figshare.com/files/$id" -o "$src/$name" || exit 1
done <<'EOF'
5767434 5767434.pdf
5767437 5767437.pdf
5110486 song.cif
4481227 4481227.cif
4481215 4481215.cif
11152961 methyl.pdf
EOF
python3 -B "$v/check_ring_pascal.py" --sources "$src" > "$src/measurements.json"
```

Compare with the [recorded measurements](data/ring-overlap/reports/pascal.json). The determinations, datasets and reported assignments are the cited authors' work. The determinant ratio, perturbation test and recomputations here are project analyses. No raw publication files are redistributed.
