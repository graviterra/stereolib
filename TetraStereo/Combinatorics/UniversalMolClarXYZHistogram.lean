import TetraStereo.Combinatorics.UniversalMolClarXYZSixRays

/-! # Exact six-class weights for the restriction to two drawings -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

def unitMass (c : Chart E) (P : Drawing E) := (size c P (anchor I)) ^ 2

theorem weight_pos (c : Chart E) (P : Drawing E) : 0 < unitMass c P := by
  have t := minimum_entry c P
  unfold unitMass
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one t) (by positivity)

def report (c : Chart E) (P Q : Drawing E) (f : Report) (z : Bits I) :=
  f ((size c P z)^2 / unitMass c P) ((size c Q z)^2 / unitMass c P)
    ((interference c P Q z).re / unitMass c P) ((interference c P Q z).im / unitMass c P)

theorem row_report (c : Chart E) (P Q : Drawing E) (f : Report)
    (h : f 0 0 0 0 = 0) (z : Bits I) :
    unitMass c P * report c P Q f z =
      evaluate f ((size c P z)^2) ((size c Q z)^2) (interference c P Q z).re
        (interference c P Q z).im := by
  have b (R : Drawing E) : size c R z = 0 ∨ size c R z = size c P (anchor I) := by
    rw [light c R z,same_anchor c R P]
    split <;> simp
  have t (R : Drawing E) : (size c R z)^2 = 0 ∨ (size c R z)^2 = unitMass c P := by
    rcases b R with g|g <;> simp [g,unitMass]
  refine six_values f h (t P) (t Q) (disjoint c P Q z) ?_ ?_ (weight_pos c P)
  · rw [quad]
    exact fun m => (mul_eq_zero.mp m).imp (fun e => by rw [e];simp) (fun e => by rw [e];simp)
  rw [quad]
  intro n
  rw [(b P).resolve_left (left_ne_zero_of_mul n),(b Q).resolve_left (right_ne_zero_of_mul n)]
  simp [unitMass,sq]

def histogram (a s : ℝ) (f : Report) :=
  (1-a) * (f 1 0 0 0 + f 0 1 0 0) +
  (a/4 + s/2) * f 1 1 1 0 + (a/4 - s/2) * f 1 1 (-1) 0 +
  a/4 * (f 1 1 0 1 + f 1 1 0 (-1))

theorem six (c : Chart E) (e : P ≠ Q) (f : Report) (h : f 0 0 0 0 = 0) :
    unitMass c P * (∑ z, report c P Q f z) = histogram (affinity c P Q) (overlap P Q) f := by
  rw [mul_sum]
  simp only [row_report c P Q f h,evaluate,sum_add_distrib,←sum_mul,←sum_div,
    sum_sub_distrib,total_size,(halves c e).1,(halves c e).2,(integrated_parts c P Q).1,
    (integrated_parts c P Q).2,histogram]
  ring

assert_kernel_only weight_pos
assert_kernel_only row_report
assert_kernel_only six
end
end TetraStereo.Clar.XYZ
