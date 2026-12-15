# Supplementary verification data

These individual downloads fill gaps between the [original](../original/) and [cumulative](../companions/) research packages and the study library. Some contain overlapping datasets or earlier versions of a study. They do not count as independent replications.

[Check the downloads](SHA256SUMS) · [Source and distribution hashes](provenance.csv) · [Manuscript guide](../)

## Molecular studies

| Package | Files covered by the top-level manifest |
| --- | ---: |
| [Two interlocked rings joined by an alkene](alkene-oriented-link.zip) | 79 |
| [Glucan conformers and cage models](glucan-and-cage-study.zip) | 76 |
| [Glycan name collisions](glycan-name-collisions.zip) | 68 |
| [Ring descriptors and chirality](ring-chirality.zip) | 42 |
| [Complete descriptor collisions](ring-descriptor-collisions.zip) | 36 |
| [Completing partial descriptors](ring-descriptor-completions.zip) | 58 |
| [Asymmetric ring returns](asymmetric-returns.zip) | 49 |
| [Borromean alkene configurations](borromean-alkene.zip) | 1311 |
| [Whitehead and related ring links](alkene-link-types.zip) | 545 |
| [Ring configuration names](ring-configuration-names.zip) | 258 |

## Version history and controls

Use these editions to inspect an earlier claim, reproduce an archived test or identify a change in the evidence. For the expanded strip and exchange results, use the [integrated package](../integrated/) and the [path study](https://github.com/graviterra/stereolib/tree/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/path).

| Package | Files covered by the top-level manifest |
| --- | ---: |
| [Free strip counts and relabeling tests](free-cages.zip) | 61 |
| [Triene identifiers](triene-identifier.zip) | 50 |
| [Common realization](common-realization.zip) | 42 |
| [Coordination observations](coordination-observation.zip) | 61 |
| [Triene completion](triene-completion.zip) | 26 |
| [Triene coordinate records](triene-coordinate-record.zip) | 39 |
| [Triene closure replay](triene-closure-replay.zip) | 55 |
| [Local ring compatibility before the exchange extension](universal-path-initial.zip) | 297 |

## Verification

Extract each ZIP separately. Run the following from its own root before reading the included guide.

~~~sh
sha256sum --quiet -c SHA256SUMS
~~~

The checksums verify the distributed bytes. Read the requirements for each computation. The studies span several software versions and include negative controls. A recorded computation can test a case without proving an assertion for every input.

The portable editions shorten workstation paths in logs, including compressed logs, and redirect references to available files. They supply a root manifest where needed. The free-strip package preserves the study and its verification inputs while omitting a superseded copy of the integrated manuscript and unrelated source chapters. Earlier package hashes identify the original archives. The separately distributed manuscripts retain their original pagination.
