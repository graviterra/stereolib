# Independently checkable C9 collision certificate

The packaged DIMACS formula asks for two inequivalent indexed configurations of the nine-carbon ring with (H,B₇) at each site that have identical ring descriptors. B₀ is hydrogen and Bₖ₊₁ is a carbon bearing H and two copies of Bₖ. The checker derives the empty clause from the exact deposited formula. The chemical interpretation also depends on the collision encoding and the forward model.

From the repository root, the certificate itself can be checked with standard Python. Neither CaDiCaL nor RDKit is needed for this command.

```sh
packet=docs/papers/data/branched-ring-identification/sat-certificate
python3 tools/check_ring_rup.py "$packet/c9-b7.cnf" "$packet/c9-b7.lrat.gz"
```

The following stronger replay uses the project Python environment with RDKit. It regenerates the molecular DIMACS, byte-compares it to the deposited predecessor, checks all three SHA-256 digests, verifies each proof addition, and tests rejection of corrupt inputs.

```sh
tmp/ring-random/venv/bin/python validation/ring-chronology/check_ring_unsat_proof.py
```

## Reproduce the files

These commands regenerate the packet in scratch space. The supplied proof was produced with CaDiCaL 2.1.3 and compressed with GNU gzip 1.14. Different solver versions may generate different valid proofs.

```sh
scratch=$(mktemp -d)
solver="$HOME/.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical"
tmp/ring-random/venv/bin/python validation/ring-chronology/check_ring_unsat_proof.py \
    --emit-cnf > "$scratch/c9-b7.cnf"
status=0
"$solver" --plain --lrat --no-binary "$scratch/c9-b7.cnf" "$scratch/c9-b7.lrat" || status=$?
test "$status" -eq 20
gzip -n -9 -c "$scratch/c9-b7.lrat" > "$scratch/c9-b7.lrat.gz"
python3 tools/check_ring_rup.py "$scratch/c9-b7.cnf" "$scratch/c9-b7.lrat.gz"
sha256sum "$scratch/c9-b7.cnf" "$scratch/c9-b7.lrat" "$scratch/c9-b7.lrat.gz"
```

The [manifest](manifest.json) records the expected hashes and sizes of the clause inventories. For each addition the checker assumes every proposed literal false. Every hint must identify a live clause with exactly one unassigned literal, until the last hint identifies a conflict. Deletions remove clauses from the live database. The last addition must derive the empty clause. All 14,291 additions use this positive-hint subset of LRAT.
