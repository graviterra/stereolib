# Replaying selected checks

Use Python 3.10 or later with assertions enabled in this folder. The three scripts require only the standard library. They read no project cache, invoke no Lean or Lake commands and use no network services.

```sh
python3 verify.py
python3 extra_checks.py
python3 rungcheck.py
```

Compare standard output with [the recorded run](results.txt).

- **verify.py** enumerates both seven-lamp equations and every perfect pairing of their fourteen positions. It counts the normalized matrix orbits through size six, checks two different compositions on 8,192 inputs, checks small four-point images, the 161-state projection, the balanced-quartet obstruction, certificate and query counts, all relative pair switches and the quadratic interpolation counterexample. It computes the sparse graph data for powers of two from 16 through 4,096. The orbit count alone does not certify a classification.
- **extra_checks.py** independently regenerates sparse graphs for every even order from six through 1,000 and checks each normalized edge system through 18 vertices. It also tests the N16 inequality and equality condition for 19,915 exact choices. The proof of the lower bound for every allowed graph is in [the graph note](../working-notes/graph.md).
- **rungcheck.py** tests 84 repairs used in [the geometry note](../working-notes/geometry.md). That note includes two additional code fragments. Its optional stress calculation uses SymPy. Verifying selected integers and tail lengths leaves the general argument to the written proof.

The subject discussions include additional focused replay observations from the research team. Universal chemical validation, the complete set of project replays, and kernel checking of new theorems are outside these scripts. The archive contains the audit and its selected checks. It omits the project manuscript and source bundles.
