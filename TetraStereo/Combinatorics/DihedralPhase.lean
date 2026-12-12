import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Orienting phase comparisons under reflection

The direct argument uses a single quantity changed by reflection. In the
absence of a low-degree such quantity, a family of zero-sum frequency lists
can still be oriented together. A common entry saves two factors in every
comparison, and a second shared entry handles two lists of length six.
For triples, crossing two failed phase identities can manufacture a
common frequency even when the original triples are disjoint.

These are algebraic statements. The normalized Fourier equations, the choice
of frequencies and the arithmetic covering the possible increments are
hypotheses, not consequences of this file.
-/

namespace TetraStereo.Combinatorics.DihedralPhase

variable {K I : Type*} [Field K]

/-- Once a probe has been oriented, the sum and the mixed observation recover
both values. A probe of degree four can thus orient quantities of degree six
using observations through degree ten. -/
theorem orient_by_probe {p q x x' y y' : K} (separates : p ≠ q)
    (total : x + x' = y + y') (mixed : p * x + q * x' = p * y + q * y') :
    x = y ∧ x' = y' := by
  have eq : (p - q) * (x - y) = 0 := by
    calc
      _ = (p * x + q * x') - (p * y + q * y') - q * ((x + x') - (y + y')) := by ring
      _ = 0 := by rw [total, mixed]; ring
  have same := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr separates))
  rw [same] at total
  exact ⟨same, add_left_cancel total⟩

/-- The normalized sum of a monomial and its reflection. The two candidate
multipliers are 1 and the reflected-to-original ratio `b`. -/
def Test (a b : K) : Prop := a + b / a = 1 + b

theorem Test.choice {a b : K} (h : Test a b) (ha : a ≠ 0) : a = 1 ∨ a = b := by
  have eq : (a - 1) * (a - b) = 0 := by
    calc
      _ = a * a + b - (1 + b) * a := by ring
      _ = (a + b / a) * a - (1 + b) * a := by rw [add_mul a, div_mul_cancel₀ _ ha]
      _ = 0 := by rw [show a + b / a = 1 + b from h, sub_self]
  exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp sub_eq_zero.mp

/-- Comparing each ratio separately allows independent orientations. Comparing
their quotients as well forces one orientation on the entire family. -/
theorem coherent_choice (a b : I → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (single : ∀ i, Test (a i) (b i))
    (pairs : ∀ i j, Test (a i / a j) (b i / b j)) :
    (∀ i, a i = 1) ∨ (∀ i, a i = b i) := by
  by_cases first : ∀ i, a i = 1
  · exact Or.inl first
  right
  obtain ⟨j, hj⟩ := not_forall.mp first
  have aj := ((single j).choice (ha j)).resolve_left hj
  intro i
  rcases (pairs i j).choice (div_ne_zero (ha i) (ha j)) with h | h
  · have same := (div_eq_one_iff_eq (ha j)).mp h
    exact ((single i).choice (ha i)).resolve_left (fun hi => hj (same.symm.trans hi))
  · have cross := (div_eq_div_iff (ha j) (hb j)).mp h
    rw [aj] at cross
    exact mul_right_cancel₀ (hb j) cross

section Frequencies

variable {X G : Type*} [AddCommGroup G]

/-- A list of supported frequencies, with repetition allowed. -/
def phase (a : X → K) (w : List X) : K := (w.map a).prod

private theorem phase_ne_zero {a : X → K} (ha : ∀ x, a x ≠ 0) (w : List X) :
    phase a w ≠ 0 := by
  induction w with
  | nil => simp [phase]
  | cons x w ih =>
    simpa only [phase, List.map_cons, List.prod_cons] using mul_ne_zero (ha x) ih

private theorem cancel_head {a : X → K} {k : X} (hk : a k ≠ 0) (u v : List X) :
    phase a (k :: u) / phase a (k :: v) = phase a u / phase a v := by
  simp only [phase, List.map_cons, List.prod_cons, mul_div_mul_left _ _ hk]

/-- A degree-nine test suffices for a family of balanced words of length at
most six with a common initial frequency `k`. The six-factor words also share
`s` in second place. For example these can be the first two terms of one
fixed triple. The five-factor words need only share `k`.

The map `f` permits an arbitrary support type, including several coordinates
at the same frequency. No tests on unsupported frequencies are required. -/
theorem orient_shared_frequency (f : X → G) (a b : X → K)
    (ha : ∀ x, a x ≠ 0) (hb : ∀ x, b x ≠ 0)
    (test : ∀ u v : List X, (u.map f).sum = (v.map f).sum → u.length + v.length ≤ 9 →
      Test (phase a u / phase a v) (phase b u / phase b v))
    (k s : X) (w : I → List X)
    (balanced : ∀ i, f k + ((w i).map f).sum = 0)
    (short : ∀ i, (w i).length ≤ 5)
    (shared : ∀ i, (w i).length = 5 → ∃ t, w i = s :: t) :
    (∀ i, phase a (k :: w i) = 1) ∨
      (∀ i, phase a (k :: w i) = phase b (k :: w i)) := by
  apply coherent_choice (fun i => phase a (k :: w i)) (fun i => phase b (k :: w i))
    (fun _ => phase_ne_zero ha _) (fun _ => phase_ne_zero hb _)
  · intro i
    have hi := short i
    have h := test (k :: w i) [] (by simpa using balanced i)
      (by simp only [List.length_cons, List.length_nil]; omega)
    simpa [phase] using h
  · intro i j
    rw [cancel_head (ha k), cancel_head (hb k)]
    have same := add_left_cancel ((balanced i).trans (balanced j).symm)
    by_cases small : (w i).length + (w j).length ≤ 9
    · exact test _ _ same small
    have hi := short i
    have hj := short j
    obtain ⟨u, hu⟩ := shared i (by omega)
    obtain ⟨v, hv⟩ := shared j (by omega)
    rw [hu, hv, cancel_head (ha s), cancel_head (hb s)]
    rw [hu, hv] at same
    simp only [List.map_cons, List.sum_cons] at same
    rw [hu, List.length_cons] at hi
    rw [hv, List.length_cons] at hj
    exact test u v (add_left_cancel same) (by omega)

end Frequencies

section Triples

variable {G : Type*} [AddCommGroup G]

/-- The phase identity for a supported sum fails at an input of frequency
`u` up to sign. With inverse phases at opposite frequencies this is a defect
of the zero-sum triple `(a,b,-(a+b))`. -/
def DefectAt (S : G → Prop) (p : G → K) (u : G) : Prop :=
  ∃ a b, (u = a ∨ u = -a) ∧ S a ∧ S b ∧ S (a + b) ∧ p (a + b) ≠ p a * p b

/-- When the two phase functions cannot have defects at a shared frequency,
every supported pair with one input from each kind of defect must obey
both phase identities. -/
theorem mixed_phase_addition {S : G → Prop} {p q : G → K}
    (shared : ∀ u, DefectAt S p u → DefectAt S q u → False)
    {u v : G} (hu : S u) (hv : S v) (sum : S (u + v))
    (left : DefectAt S p u) (right : DefectAt S q v) :
    p (u + v) = p u * p v ∧ q (u + v) = q u * q v := by
  constructor
  · by_contra bad
    refine shared v ?_ right
    refine ⟨v, u, Or.inl rfl, hv, hu, ?_, ?_⟩
    · rw [add_comm]; exact sum
    · rw [add_comm, mul_comm]; exact bad
  · by_contra bad
    exact shared u left ⟨u, v, Or.inl rfl, hu, hv, sum, bad⟩

/-- Suppose two supported triples are written as sums `a+b` and `x+y`.
If the three cross sums `a+x`, `b-x`, `y-a` are supported, the triples
cannot have opposite defects. Indeed, replacing the first two inputs by
`(a+x,b-x)` and `(a+x,y-a)` preserves the respective products and puts
the same frequency in both triples. The arithmetic choice of the input
order and signs, and the rule for shared frequencies, are explicit hypotheses. -/
theorem cross_triple_defects {S : G → Prop} {p q : G → K}
    (neg : ∀ u, S u → S (-u))
    (pinv : ∀ u, S u → p u * p (-u) = 1)
    (qinv : ∀ u, S u → q u * q (-u) = 1)
    (shared : ∀ u, DefectAt S p u → DefectAt S q u → False)
    {a b x y : G} (ha : S a) (hb : S b) (hab : S (a + b))
    (hx : S x) (hy : S y) (hxy : S (x + y))
    (hax : S (a + x)) (hbx : S (b - x)) (hya : S (y - a)) :
    p (a + b) = p a * p b ∨ q (x + y) = q x * q y := by
  by_cases good : p (a + b) = p a * p b
  · exact Or.inl good
  right
  by_contra bad
  have da : DefectAt S p a := ⟨a, b, Or.inl rfl, ha, hb, hab, good⟩
  have dx : DefectAt S q x := ⟨x, y, Or.inl rfl, hx, hy, hxy, bad⟩
  have db : DefectAt S p b := by
    refine ⟨b, a, Or.inl rfl, hb, ha, ?_, ?_⟩
    · rw [add_comm]; exact hab
    · rw [add_comm, mul_comm]; exact good
  have dy : DefectAt S q y := by
    refine ⟨y, x, Or.inl rfl, hy, hx, ?_, ?_⟩
    · rw [add_comm]; exact hxy
    · rw [add_comm, mul_comm]; exact bad
  rw [sub_eq_add_neg] at hbx hya
  obtain ⟨pa, qa⟩ := mixed_phase_addition shared ha hx hax da dx
  have pb := (mixed_phase_addition shared hb (neg x hx) hbx db
    ⟨x, y, Or.inr rfl, hx, hy, hxy, bad⟩).1
  have hay : S (-a + y) := by rw [add_comm]; exact hya
  have qy := (mixed_phase_addition shared (neg a ha) hy hay
    ⟨a, b, Or.inr rfl, ha, hb, hab, good⟩ dy).2
  have ab : a + x + (b + -x) = a + b := by rw [add_add_add_comm, add_neg_cancel, add_zero]
  have xy : a + x + (-a + y) = x + y := by rw [add_add_add_comm, add_neg_cancel, zero_add]
  apply shared (a + x)
  · refine ⟨a + x, b + -x, Or.inl rfl, hax, hbx, ab.symm ▸ hab, ?_⟩
    rw [ab, pa, pb, mul_mul_mul_comm, pinv x hx, mul_one]
    exact good
  · refine ⟨a + x, -a + y, Or.inl rfl, hax, hay, xy.symm ▸ hxy, ?_⟩
    rw [xy, qa, qy, mul_mul_mul_comm, qinv a ha, one_mul]
    exact bad

end Triples

section Increments

variable {G : Type*} [AddCommGroup G]

/-- For the two increments `x,y`, either a translated three-point path is
supported or two supported triples with common sum `t` realize the same
addition. In a cyclic unit block the second option handles the obstruction
to fitting three points into the two nonzero residue classes modulo three. -/
def Covered (S : G → Prop) (t x y : G) : Prop :=
  (∃ a, S a ∧ S (a + x) ∧ S (a + (x + y))) ∨
  (∃ a b c, S a ∧ S b ∧ S c ∧ S (a + x) ∧ S (b + y) ∧ S (c + (x + y)) ∧
    a + b + (c + (x + y)) = t)

/-- Equal products on pairs with equal sum make each increment independent
of the starting point. A single fibre of triple products then suffices to
prove multiplicativity on the specified additive domain `E`. No values of
the resulting function outside `E` are prescribed. -/
theorem multiplicative_increments (S E : G → Prop) (p : G → K) (t : G) (value : K)
    (nz : ∀ a, S a → p a ≠ 0)
    (closed : ∀ x y, E x → E y → E (x + y))
    (realized : ∀ x, E x → ∃ a, S a ∧ S (a + x))
    (pairs : ∀ a b c d, S a → S b → S c → S d → a + b = c + d →
      p a * p b = p c * p d)
    (triples : ∀ a b c, S a → S b → S c → a + b + c = t →
      p a * p b * p c = value)
    (cover : ∀ x y, E x → E y → Covered S t x y) :
    ∃ F : G → K, (∀ x, E x → F x ≠ 0) ∧
      (∀ x a, E x → S a → S (a + x) → p (a + x) = F x * p a) ∧
      (∀ x y, E x → E y → F (x + y) = F x * F y) := by
  have exists_ratio : ∀ x, ∃ r : K, E x →
      r ≠ 0 ∧ ∀ a, S a → S (a + x) → p (a + x) = r * p a := by
    intro x
    by_cases hx : E x
    · obtain ⟨b, hb, hbx⟩ := realized x hx
      refine ⟨p (b + x) / p b, fun _ => ⟨div_ne_zero (nz _ hbx) (nz _ hb), ?_⟩⟩
      intro a ha hax
      apply mul_right_cancel₀ (nz _ hb)
      calc
        _ = p (b + x) * p a := pairs _ _ _ _ hax hb hbx ha (by ac_rfl)
        _ = p (b + x) / p b * p a * p b := by
          rw [mul_right_comm (p (b + x) / p b), div_mul_cancel₀ _ (nz _ hb)]
    · exact ⟨1, fun h => (hx h).elim⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice exists_ratio
  refine ⟨F, fun x hx => (hF x hx).1, fun x a hx => (hF x hx).2 a, ?_⟩
  intro x y hx hy
  have dx := (hF x hx).2
  have dy := (hF y hy).2
  have dxy := (hF (x + y) (closed x y hx hy)).2
  rcases cover x y hx hy with ⟨a, ha, hax, haxy⟩ | ⟨a, b, c, ha, hb, hc, hax, hby, hcxy, ht⟩
  · apply mul_right_cancel₀ (nz _ ha)
    rw [← dxy a ha haxy]
    rw [← add_assoc] at haxy ⊢
    rw [dy _ hax haxy, dx _ ha hax]
    ring
  · have ht' : (a + x) + (b + y) + c = t := by
      rw [← ht]
      ac_rfl
    have equal := (triples _ _ _ ha hb hcxy ht).trans (triples _ _ _ hax hby hc ht').symm
    rw [dxy _ hc hcxy, dx _ ha hax, dy _ hb hby] at equal
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz _ ha) (nz _ hb)) (nz _ hc))
    calc
      _ = p a * p b * (F (x + y) * p c) := by ring
      _ = F x * p a * (F y * p b) * p c := equal
      _ = _ := by ring

end Increments

end TetraStereo.Combinatorics.DihedralPhase

assert_kernel_only TetraStereo.Combinatorics.DihedralPhase.orient_by_probe
assert_kernel_only TetraStereo.Combinatorics.DihedralPhase.Test.choice
assert_kernel_only TetraStereo.Combinatorics.DihedralPhase.coherent_choice
assert_kernel_only TetraStereo.Combinatorics.DihedralPhase.orient_shared_frequency
assert_kernel_only TetraStereo.Combinatorics.DihedralPhase.mixed_phase_addition
assert_kernel_only TetraStereo.Combinatorics.DihedralPhase.cross_triple_defects
assert_kernel_only TetraStereo.Combinatorics.DihedralPhase.multiplicative_increments
