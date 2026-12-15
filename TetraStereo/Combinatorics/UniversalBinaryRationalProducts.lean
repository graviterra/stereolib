import TetraStereo.Combinatorics.UniversalBinaryRationalChannel
import TetraStereo.Combinatorics.UniversalBinaryWord

/-!
# Two products per numerator channel

Each channel sums two unsigned products. Five multipliers and two adders
suffice for each of addition, subtraction and multiplication. The output
assembles their wires without a copy gate.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Fraction
open HexagonCage.Runtime

def pair (a b c d : Word) : Meter Word :=
  let p := mul a b
  let q := mul c d
  let z := add p.out q.out
  ⟨z.out, p.steps + q.steps + z.steps⟩

def assemble (p n d : Meter Word) : Meter Fraction :=
  ⟨⟨p.out, n.out, d.out⟩, p.steps + n.steps + d.steps⟩

def plus (x y : Fraction) : Meter Fraction :=
  assemble (pair x.pos y.den x.den y.pos) (pair x.neg y.den x.den y.neg) (mul x.den y.den)

def minus (x y : Fraction) : Meter Fraction := plus x y.flip

def times (x y : Fraction) : Meter Fraction :=
  assemble (pair x.pos y.pos x.neg y.neg) (pair x.pos y.neg x.neg y.pos) (mul x.den y.den)

theorem pair_val (a b c d : Word) :
    val (pair a b c d).out = val a * val b + val c * val d := by
  simp only [pair, add_val, mul_val]

variable {x y : Fraction}

theorem plus_spec (hx : x.Valid) (hy : y.Valid) :
    (plus x y).out.Valid ∧ (plus x y).out.read = x.read + y.read := by
  simp only [plus, assemble, Valid, read, pair_val, mul_val]
  exact ⟨Nat.mul_pos hx hy, quotient_add hx hy⟩

theorem minus_spec (hx : x.Valid) (hy : y.Valid) :
    (minus x y).out.Valid ∧ (minus x y).out.read = x.read - y.read := by
  simpa only [minus, flip_read, sub_eq_add_neg] using plus_spec hx (flip_valid hy)

theorem times_spec (hx : x.Valid) (hy : y.Valid) :
    (times x y).out.Valid ∧ (times x y).out.read = x.read * y.read := by
  simp only [times, assemble, Valid, read, pair_val, mul_val]
  exact ⟨Nat.mul_pos hx hy, quotient_mul hx hy⟩

private theorem product_bounds {a b : Word} {s t : ℕ} (ha : a.length ≤ s) (hb : b.length ≤ t) :
    (mul a b).out.length ≤ s+t ∧ (mul a b).steps ≤ 40*(s+1)*(t+1) := by
  refine ⟨(mul_length a b).trans (Nat.add_le_add ha hb), (mul_steps a b).trans ?_⟩
  gcongr

private theorem pair_bounds {a b c d : Word} {s t : ℕ}
    (ha : a.length ≤ s) (hb : b.length ≤ t) (hc : c.length ≤ s) (hd : d.length ≤ t) :
    (pair a b c d).out.length ≤ s+t+1 ∧ (pair a b c d).steps ≤ 160*(s+1)*(t+1) := by
  obtain ⟨lp, cp⟩ := product_bounds ha hb
  obtain ⟨lq, cq⟩ := product_bounds hc hd
  simp only [pair]
  refine ⟨(add_length _ _).trans (Nat.succ_le_succ (max_le lp lq)), ?_⟩
  linarith only [lp, lq, cp, cq, add_steps (mul a b).out (mul c d).out,
    area s t, Nat.zero_le s, Nat.zero_le t]

private theorem assemble_bounds {p n d : Meter Word} {s t : ℕ}
    (hp : p.out.length ≤ s+t+1 ∧ p.steps ≤ 160*(s+1)*(t+1))
    (hn : n.out.length ≤ s+t+1 ∧ n.steps ≤ 160*(s+1)*(t+1))
    (hd : d.out.length ≤ s+t ∧ d.steps ≤ 40*(s+1)*(t+1)) :
    (assemble p n d).out.width ≤ s+t+2 ∧ (assemble p n d).steps ≤ 400*(s+1)*(t+1) := by
  simp only [assemble, width]
  constructor
  · exact max_le ((max_le hp.1 hn.1).trans (Nat.le_succ _))
      (hd.1.trans (Nat.le_add_right _ _))
  · linarith only [hp.2, hn.2, hd.2, Nat.zero_le s, Nat.zero_le t, Nat.zero_le (s*t)]

theorem plus_bounds (x y : Fraction) :
    (plus x y).out.width ≤ x.width+y.width+2 ∧
    (plus x y).steps ≤ 400*(x.width+1)*(y.width+1) :=
  assemble_bounds
    (pair_bounds x.pos_le y.den_le x.den_le y.pos_le)
    (pair_bounds x.neg_le y.den_le x.den_le y.neg_le)
    (product_bounds x.den_le y.den_le)

theorem minus_bounds (x y : Fraction) :
    (minus x y).out.width ≤ x.width+y.width+2 ∧
    (minus x y).steps ≤ 400*(x.width+1)*(y.width+1) := by
  simpa only [minus, flip_width] using plus_bounds x y.flip

theorem times_bounds (x y : Fraction) :
    (times x y).out.width ≤ x.width+y.width+2 ∧
    (times x y).steps ≤ 400*(x.width+1)*(y.width+1) :=
  assemble_bounds
    (pair_bounds x.pos_le y.pos_le x.neg_le y.neg_le)
    (pair_bounds x.pos_le y.neg_le x.neg_le y.pos_le)
    (product_bounds x.den_le y.den_le)

assert_kernel_only plus_spec
assert_kernel_only minus_spec
assert_kernel_only times_spec
assert_kernel_only plus_bounds
assert_kernel_only minus_bounds
assert_kernel_only times_bounds

end TetraStereo.Combinatorics.Universal.Binary.Fraction
