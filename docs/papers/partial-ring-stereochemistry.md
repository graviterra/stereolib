# Two incompatible observations of one cage produce the same SMILES

On a C₄₆H₇₆ cage with three distinguishable alkene spokes, it is possible to know the relative geometry of two spokes while leaving the third spoke and all four bridgeheads unspecified. Two records of that kind allow mutually exclusive molecular configurations. In RDKit 2025.09.6 with InChI 1.07.3, ordinary import of their distinct Standard InChIs followed by canonical isomeric SMILES export gives the same string, even with newer stereo perception enabled. The source identifiers contain enough information to reverse this loss if they are retained. [The two records, including unlabelled SMILES that preserve the observation](data/alkene-theta/partial-exchange.tsv)

## What could actually be known about the molecule?

Label the three double bonds A, B and C in order of increasing left arm length. Each spoke connects a pair of left bridgeheads to a pair of right bridgeheads through its same-side alkene carriers. Travel outward through B and back through C. If their matchings agree, the walk returns to the starting left bridgehead. If they differ, it reaches the other one. Both outcomes are independent of which hub in either pair was initially called “first”. This comparison requires no configuration at A and no tetrahedral assignment. [Cage drawing and derivation](alkene-network-switching.md)

Of the 40 fully specified graph configurations, 20 allow the first observation and 20 allow the second. Their intersection is empty. Complementing C alone pairs the two sets bijectively because this change commutes with the two hub exchanges. Lean also enumerates their cardinalities and checks disjointness. The identifiers in the deposit differ at just one sign in the double-bond layer, while both retain the same unknown entry. Once these two records have been reduced to their common stock SMILES, the distinction cannot be reconstructed. [Lean check](../../validation/ring-chronology/AlkeneNetworkSwitching.lean) · [Exhaustive replay](../../validation/ring-chronology/check_partial_cage_exchange.py)

The original double-bond layers and the result of ordinary import can be compared directly.

| B–C walk | Standard InChI double-bond layer |
|---|---|
| Returns to the starting bridgehead | `/b42-41-,44-43-,46-45?` |
| Reaches its twin | `/b42-41-,44-43+,46-45?` |

Both convert to the following canonical isomeric SMILES in RDKit 2025.09.6 under either perception setting.

```text
C1CCC2CCCC3=C4CCCC5CCCC6=C(C1)CCCCC(CCC3)CCC(=C(CCC5)CCCC(CCC6)CCC4)CC2
```

## What survives exchange?

We allowed three states at each of the seven sites, two configurations or unspecified. Among the 2,187 indexed records are **621 distinct observations** up to molecular symmetry. Burnside's lemma gives this count directly. The identity fixes 2,187 records. Exchanging just the left hubs fixes 27, as does exchanging just the right hubs. Exchanging both pairs fixes 243. Dividing their sum by four gives 621. These observations permit **540 distinct sets of fully specified configurations**. For example, with no specified hands, a single specified spoke gives no information about which of the 40 complete configurations is present. The two-spoke observation above does.

| Route on this skeleton | Legacy perception | Newer perception |
|---|---:|---:|
| Full Standard InChI → ordinary molecule → stock SMILES → ordinary molecule → same full InChI, fully specified | 8/40 | 40/40 |
| Same route, all observations including unspecified sites | 270/621 | 504/621 |
| Verified recovery from full InChI → unlabelled directional SMILES → frame-preserving read, all observations | 621/621 | 621/621 |
| Verified recovery → ordinary SMILES import, canonical rewrite and re-import → same full InChI | 270/621 | 621/621 |

These results qualify our earlier finding of a canonical SMILES collision for four computed geometries. Newer RDKit perception preserves all 40 complete records on this skeleton. It also reads **all 621 repaired strings** with ordinary SMILES operations. The failure in the example above can occur earlier, on the route from the full InChI. A consumer retaining only the lossy intermediate cannot recover it by changing settings afterwards. The two perception modes are documented by [RDKit](https://www.rdkit.org/docs/RDKit_Book.html#stereochemistry). Our counts refer to the pinned versions and routes in the table.

### Which changes admit additional configurations?

[Explore the records side by side](https://www.graviterra.org/stereolib-compare). For each of the 621 original InChIs, compare the set of complete graph configurations before conversion and after reading back the ordinary SMILES. The [replay](../../validation/ring-chronology/check_partial_cage_exchange.py) also regenerates the identifier immediately after import. In this experiment every observed loss was present at that point.

| RDKit perception | Unchanged identifier | Changed identifier, same possible configurations | More possibilities |
| --- | ---: | ---: | ---: |
| Newer | 504 | 81 | 36 |
| Legacy | 270 | 81 | 270 |

All 81 changes with unchanged completion sets erase a single specified spoke. For all 36 strict enlargements under newer perception, B and C were specified and A was open. Erasing the two frames doubles the number of allowed configurations in each case. The four bridgehead settings survive. This distinction between lost record detail and additional compatible configurations is specific to the studied cage and conversion routes.

The recovery tool imports the skeleton and retained tetrahedral information. On the cage it tries the compatible patterns of specified, unspecified and reversed alkene frames. On a fully specified circuit of equal path pairs it needs only two candidates, one per circuit parity, regardless of the number of alkenes. It accepts exactly one molecular configuration class that regenerates the **entire original Standard InChI**. It then writes ordinary directional SMILES, reads the local bonds before stereo cleanup, and checks the class and full identifier again. The tool uses no substitute isotopes or coordinates for this inverse. It does not invert a hashed InChIKey. [Implementation](../../tools/ring_alkene_exchange.py) · [Fully specified controls](../../validation/ring-chronology/check_ring_alkene_exchange.py)

## The experimental control

James A. Marshall and Morris Lewellyn synthesized [10.10]betweenanene **13t** and its cis isomer **13c**. Their footnote 8 discusses the naming difficulty posed by the two bridges. Both perception modes still merge the ordinary directional SMILES inputs for this pair. Starting separately from the full Standard InChIs for their reported structures, our inverse recovered the two bridge arrangements and wrote distinct unlabelled strings. The calculation reproduces a distinction the authors had already established experimentally. It assigns no new E/Z names. The C₄₆ cage is a computational extension, and its 40 configurations are graph classes. Four have saved computed local minima. [Marshall and Lewellyn, *JACS* **99**, 3508–3510 (1977)](https://doi.org/10.1021/ja00452a057) · [Original footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) · [Betweenanene control and identifiers](betweenanene-bridge-stereochemistry.md)

## Reproduce the decisive comparison

With RDKit 2025.09.6 and NumPy installed, run from the repository root.

```sh
python3 validation/ring-chronology/check_partial_cage_exchange.py
python3 validation/ring-chronology/check_ring_alkene_exchange.py
python3 tools/ring_alkene_exchange.py --sdf docs/papers/data/alkene-theta/001.sdf
python3 tools/ring_alkene_exchange.py --partial "$(awk -F '\t' 'NR==2 {print $2}' docs/papers/data/alkene-theta/partial-exchange.tsv)"
```

The independent coordinate check covers the four cage geometries and both circuit configurations on each of the C₃₆ and C₄₄ skeletons. The SMILES and InChI comparisons use a single RDKit distribution with its bundled InChI library. They establish reproducibility on these examples. Independent toolkit behavior, additional ring families, experimental stability and universal IUPAC nomenclature remain separate questions.
