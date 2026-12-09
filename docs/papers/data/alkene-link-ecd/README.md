# Electronic circular dichroism calculations for the alkene-linked rings

The [research note](../../alkene-link-ecd.md) interprets these singly computed, gas-phase vertical transitions. Each case directory contains the exact optical input `geom.xyz` in ångströms, the ground-state output `gs.log.gz`, the excited-state output `spectrum.log.gz`, and `tda.dat` with all transitions found using a 10 eV cutoff. The six DATXY columns give the state index, excitation energy in eV, length and velocity oscillator strengths, length rotatory strength, and corrected velocity rotatory strength. The last two are in 10⁻⁴⁰ cgs. All 57 spectra, including mirrors, were calculated separately.

| Cases | Geometry source |
|---|---|
| `linked-N`, `free-N` | Exact XYZ of the previously [deposited GFN2-xTB structures](../alkene-linked-rings/), with N carbons in each ring |
| Names ending in `-mirror` | The corresponding parent with the x coordinate negated on every atom |
| `ethylene` | Exactly planar achiral control |
| `conf-SEED` | Unrestrained conformer search from linked-24, with a different initial displacement for each seed |
| `relax_SHIFT` | One ring was rotated about the C=C by the named angle in degrees, relaxed with a force-field torsional restraint, then fully released and optimized |
| `constrained_SHIFT` | The original linked-24 structure was separately optimized with the indicated shift in target dihedral in degrees |
| `path-N` | All-atom Cartesian interpolation at N/10000 from linked-24 to constrained_-40, without relaxation |

## Recalculate a spectrum

Acquire the [xtb4stda v1.0 release](https://github.com/grimme-lab/xtb4stda/releases/tag/v1.0), including the x86-64 binaries `xtb4stda` and `stda_v1.6.1`. The v1.0 source archive supplies the hidden parameter files `.xtb4stdarc`, `.param_stda1.xtb`, and `.param_stda2.xtb` in its top directory. The following command takes paths to your own copies and writes a stick spectrum. These binaries were used with one thread and an unlimited process stack on Linux. No binary is redistributed in this repository.

```sh
ulimit -s unlimited
python3 tools/alkene_link_ecd.py calculate \
    --xyz docs/papers/data/alkene-link-ecd/linked-24/geom.xyz \
    --output tmp/linked-24-replay.dat \
    --xtb4stda /path/to/xtb4stda --stda /path/to/stda_v1.6.1 \
    --parameters /path/to/xtb4stda-1.0
python3 tools/alkene_link_ecd.py summary tmp/linked-24-replay.dat
```

The wrapper makes an isolated working directory, sets `XTB4STDAHOME` to a short relative path, runs `xtb4stda geom.xyz` followed by `stda -xtb -e 10`, and checks both completion messages. The restricted closed-shell calculations use the defaults. The released ground-state binary's SHA-256 begins with `7ece5b7b8959a8a4` and the excited-state binary's with `3875e203acafa7c2`. Full executable and parameter hashes are in [software.sha256](software.sha256).

## Geometry optimization

The deposited `start.xyz` files reproduce each new optimization without rerunning the search. From a fresh directory containing a copy of that input and, for a constrained case, `constraint.inp`, use xTB 6.7.1 with one thread.

```sh
xtb start.xyz --gfn 2 --opt tight --parallel 1 >opt.log 2>&1
# For a constrained case include --input constraint.inp in the command above.
xtb xtbopt.xyz --gfn 2 --sp --parallel 1 >sp.log 2>&1
```

For the 28 random trials the seeds were 71, 194, 127, 331, 75, 154, and the integers from 220 through 241. For each trial, starting from the linked-24 SDF, an independent Gaussian displacement with standard deviation 0.80 Å per axis was assigned to each carbon in atom order using NumPy's `default_rng(seed)`. Each attached H moved with its carbon. MMFF94 minimization in RDKit 2025.09.6 used a 100 Å nonbonded threshold and at most 5,000 iterations. The 22 converged starts with *J* = −1 were retained for quantum refinement. The four `relax` preparations used torsion force constants of 20, 5 and then 0 in the RDKit MMFF convention around the rotated dihedral, a ±0.02° interval and up to 3,000 iterations at each step. In the five `constrained` preparations, the harmonic xTB restraint was applied directly to the original, SDF-precision geometry with force constant 1.0 and one-based atom indices 2,1,37,36. The files distinguish the requested angle from the realized one. After optimization all 31 cases have a separate unrestrained single-point log and Wiberg bond order file. Optimizer energies for constrained structures include the restraint energy, so only the unrestrained values should be compared. Logs abbreviate the local xTB executable path.

Only the lowest new freely optimized structure, `conf-234`, was additionally checked with `xtb geom.xyz --gfn 2 --hess --parallel 1`. The Hessian log and all 420 modes are deposited. The original eight parents have separately archived frequency evidence. Reported samples are individual geometries and carry no solution ensemble weights.

## Replay the evidence

```sh
python3 validation/ring-chronology/check_alkene_link_ecd.py
```

The replay uses RDKit and needs no quantum executable or Lean build. It checks the [file hashes](SHA256SUMS), the spectrum log's coordinates and rounded transition table, the parent geometries and exact mirrors, the all-atom connectivity and signed links, the independently calculated Wiberg indices, and a geometric certificate along the optical sign-reversal interpolation. Each of the nine intermediate structures is reconstructed exactly from its endpoints. The plotted lines join calculations and do not represent a fit.
