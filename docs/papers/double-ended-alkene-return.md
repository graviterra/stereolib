# Both ends of an unsymmetrical cycloalkene can change ligand priority on return

Consider a ring-cis cyclooct-1-ene with a straight heptyl chain at one alkene carbon and a straight octyl chain at the other. Rank the exterior ring bond against the pendant chain separately at each end. Starting fresh at either carbon makes its ring ligand senior. Entering that same carbon from its partner makes its pendant senior. Both changes occur at sphere VIII. The unequal chain lengths prevent any symmetry from exchanging the alkene carbons.

| History used at the heptyl and octyl ends | Senior at heptyl end | Senior at octyl end | Ring-cis geometry |
| --- | --- | --- | --- |
| Fresh, fresh | Ring | Ring | Z |
| Entered, entered | Heptyl | Octyl | Z |
| Fresh, entered | Ring | Octyl | E |
| Entered, fresh | Heptyl | Ring | E |

In particular, starting a shared tree at either carbon gives the same descriptor while giving a different pair of senior ligands. Under the endpoint-by-endpoint interpretation used for [1-octylcyclooctene](octylcyclooctene-root-assignment.md), the assignment here is *Z*. The agreement of the two shared-tree readings cannot establish that assignment.

## The exact chain-length condition

Let the ring have size *r* ≥ 3, with a straight, unlabelled alkyl chain at each alkene carbon and an unsubstituted methylene at every remaining ring position. Write *L* ≥ 1 for the length of the pendant at the end under comparison. Count its directly attached carbon as sphere I. The other pendant can have any positive length.

The exterior ring path and pendant each start with carbon. Through their common methylene segment each continuing parent has children C,H,H. At distance *r* − 1 the exterior path reaches the other alkene carbon. Fresh and entered constructions both record atomic number six there. The fresh occurrence then supplies two copies of the starting carbon and the real first carbon of the other pendant. The entered occurrence is terminal. The decisive child rows are therefore as follows. A zero denotes an absent child slot.

| Pendant length | First differing sphere | Fresh ring row | Entered ring row | Pendant row |
| --- | --- | --- | --- | --- |
| *L* < *r* − 1 | *L* + 1 | C,H,H | C,H,H | H,H,H |
| *L* = *r* − 1 | *r* | C,C,C | 0,0,0 | H,H,H |
| *L* > *r* − 1 | *r* | C,C,C | 0,0,0 | C,H,H |

These are strict Rule 1a differences. Thus the senior switches exactly when *L* ≥ *r* − 1. Both ends switch exactly when the shorter pendant has at least *r* − 1 carbons. Choosing lengths *r* − 1 and *r* gives a family without endpoint-exchange symmetry. Each endpoint is identifiable by the size of the tree attached to it outside the unique cycle. This calculation concerns ligand ranking. Printing an E/Z descriptor in a preferred name also depends on ring size and naming rules.

## Relation to earlier tests

The [archived didecyl controls](../../validation/ring-chronology/random-rings/endocyclic-closure/bond-orientation.md) already demonstrate simultaneous switches in saved cis and trans geometries. [Dipentylcyclohexene](../../validation/ring-chronology/random-rings/endocyclic-closure/vacancy-at-return.md) already illustrates the equal-length boundary. The [straight-chain profile proof](../../validation/ring-chronology/random-rings/endocyclic-closure/README.md) treats an H-bearing partner, whose fresh return row is C,C,H. The calculation here replaces H by carbon and applies the resulting threshold at both ends independently. It explains why simultaneous sensitivity survives loss of the symmetry used in the didecyl controls. The [molecular replay](alkene-methyl-transfer/README.md) tests the heptyl/octyl example and matched fluorinated structures. No synthesis, external name record or IUPAC adjudication is claimed for it.
