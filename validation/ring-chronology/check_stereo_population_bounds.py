"""Certify the worst-case population ambiguity at matched or noisy signal means."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_population_bounds import bounds


def check(rows, target, expected, tolerances=None):
    certificate = bounds(rows, target, tolerances)
    hi = certificate["high"]
    lo = certificate["low"]
    coeff = certificate["signal_coefficients"]
    errors = tolerances if tolerances is not None else [0]*len(rows)
    assert min(hi+lo) >= 0 and sum(hi) == sum(lo) == 1
    dif = [h-l for h,l in zip(hi,lo)]
    assert all(abs(sum(a*b for a,b in zip(row,dif))) <= e for row,e in zip(rows,errors))
    delta = sum(a*b for a,b in zip(target,dif))
    residual = [g-sum(c*r[i] for c,r in zip(coeff, rows)) for i,g in enumerate(target)]
    assert expected == certificate["gap"] == delta
    assert expected == max(residual)-min(residual)+sum(abs(c)*e for c,e in zip(coeff,errors))
    return certificate


def check_all():
    words = ("ZZZ", "EEZ", "EZE", "ZEE")
    signals = [[int(w[i] == "E") for w in words] for i in range(3)]
    target = [1,0,0,0]
    assert check(signals,target,0)["signal_coefficients"] == [Q(-1,2)]*3
    check(signals,target,Q(3,100),[Q(1,50)]*3)
    check([signals[0],signals[0],signals[2]],target,Q(1,2))
    check([],target,1)
    check([],[-3]*4,0)
    # Two poses in each of two classes. Pure-class intervals are disjoint.
    # At signal mean 1, mixing states 0 and 2 equally attains target 1/2;
    # state 1 alone attains 0. Subtracting half the signal leaves residuals
    # in [-1/2, 0], proving the same upper bound at every shared mean.
    signal = [0, 1, 2, 3]
    indicator = [0, 0, 1, 1]
    assert Q(signal[0] + signal[2], 2) == signal[1]
    assert Q(indicator[0] + indicator[2], 2) - indicator[1] == Q(1, 2)
    assert [g - Q(s, 2) for g, s in zip(indicator, signal)] == [0, Q(-1, 2), 0, Q(-1, 2)]
    check([signal], indicator, Q(1, 2))
    bits = list(product((-1,1),repeat=4))
    all_e = [int(all(b[i] != b[i-1] for i in range(4))) for b in bits]
    adjacent = [int(b.count(1) % 2) for b in bits]
    rows = []
    for size in (1,2,3):
        for axes in combinations(range(4),size):
            cols = []
            for b in bits:
                value = 1
                for i in axes:
                    value *= b[i]
                cols.append(value)
            rows.append(cols)
    check(rows,all_e,Q(1,4))
    check(rows,adjacent,1)
    parity = [1-2*a for a in adjacent]
    check(rows+[parity],all_e,0)
    # Independent known ranges for exchange of mass between two states.
    for scale in range(1,5):
        for eps in range(7):
            check([[3,3+scale]],[1,-2],3*min(Q(1),Q(eps,scale)),[eps])
    script = Path(__file__).resolve().parents[2]/"tools/stereo_population_bounds.py"
    result = subprocess.run([sys.executable,str(script)],input='{"signals":[[0,1]],"target":[0,1],"tolerances":[0.02]}',
                            capture_output=True,text=True,check=True)
    assert json.loads(result.stdout)["gap"]=="1/50"
    for invalid in ({"target":[],"signals":[]},{"target":[0,1],"signals":[[1]]},
                    {"target":[1],"signals":[],"tolerances":None}):
        failure = subprocess.run([sys.executable,str(script)],input=json.dumps(invalid),capture_output=True,text=True)
        assert failure.returncode != 0 and not failure.stdout
    print("Exact primal populations and matching upper bounds: tetraene all-E gap 1/4, adjacent-E gap 1, gap 0 with parity.")
    print("Triene all-Z gap 3/100 at pairwise readout tolerance 1/50; calibration, degeneracy and CLI controls passed.")
    print("Separated pure-class signal intervals: sharp population gap 1/2 at matched mean 1.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    check_all()
