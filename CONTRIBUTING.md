# Contributing

Contributions to stereochemical specifications, Lean proofs, executable algorithms, examples,
and build tooling are welcome. Read [README.md](README.md) and [BUILDING.md](BUILDING.md) first.

For a proof change, state the exact theorem and assumptions. Preserve the distinction between
an evaluator's operational behavior and its independent chemical meaning. Do not introduce
`sorry`, `admit`, or axioms in place of proofs. Keep existing import paths compatible.

For a chemistry issue, provide a molecular representation, geometry or stereochemical
configuration, expected assignment, and the relevant sequence-rule reasoning. A counterexample
is useful even when a repair is not yet known.

Run focused checks for the changed modules under aggregate memory limits, and report which
checks actually ran. Use `python3 -B tools/check_source_tree.py` for a static source check.
The source check and CI do not certify chemical completeness or compile the proof library.

Keep changes focused, describe remaining limitations, and credit mathematical, chemical, and
software contributions. Follow the [Code of Conduct](CODE_OF_CONDUCT.md). Report sensitive
issues through the process in [SECURITY.md](SECURITY.md).

## Adding a research result

Add a short entry to the relevant topic in the [research library](docs/research-notes/README.md).
Lead with the finding and its model or dataset. Link the paper, the exact Lean statement,
the replay and the interactive example where available. Say which claims each one supports,
including any open chemical interpretation. Link a new version from the existing entry and
retain earlier identifiers, headings and package paths so published citations keep working.

Keep three representative examples in the project README. Select for scientific range,
clear assumptions and reproducible evidence. When a selection changes, keep its study in
the library. Routine releases belong in the topic index.
