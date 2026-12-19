import TetraStereo.Combinatorics.UniversalSpinTriangleCentered
import Mathlib.Algebra.Order.Field.Basic

/-!
# Similarity along a whole circle of triangle couplings

For two centered weights with equal squared radius, write their perturbations
as X and Y. Away from antipodes, P + X + Y is an invertible intertwiner.
The rotation polynomial W handles antipodes, including the zero-radius case.
All observables commuting with both triangle generators survive unchanged.
-/

noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Triangle

variable {A k : Type*} [Ring A] [Field k] [Algebra k A]

/-- Similarity by a change of basis preserving every operator that commutes
with both triangle generators. -/
def CircleSimilar (L R X Y : A) : Prop :=
  ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧ U * X * V = Y ∧
    ∀ C : A, Commute L C → Commute R C → Commute U C

theorem CircleSimilar.background {L R X Y : A} (h : CircleSimilar L R X Y) :
    ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
      (∀ C : A, Commute L C → Commute R C → U * C * V = C) ∧
      ∀ H₀ : A, Commute L H₀ → Commute R H₀ → U * (H₀ + X) * V = H₀ + Y := by
  obtain ⟨U, V, huv, hvu, hxy, hc⟩ := h
  have fixed (C : A) (hl : Commute L C) (hr : Commute R C) : U * C * V = C := by
    rw [(hc C hl hr).eq, mul_assoc, huv, mul_one]
  refine ⟨U, V, huv, hvu, fixed, fun H₀ hl hr => ?_⟩
  rw [mul_add, add_mul, fixed H₀ hl hr, hxy]

private theorem circle_step {L R p X Y : A} {r : k}
    (hp : p ^ 2 = p) (hpx : p * X = 0) (hxp : X * p = 0)
    (hpy : p * Y = 0) (hyp : Y * p = 0)
    (heq : X ^ 2 = Y ^ 2) (hsq : (X + Y) ^ 2 = r • (1 - p)) (hr : r ≠ 0)
    (hcomm : ∀ C : A, Commute L C → Commute R C → Commute (p + (X + Y)) C) :
    CircleSimilar L R X Y := by
  let U := p + (X + Y)
  let V := p + r⁻¹ • (X + Y)
  have hps : p * (X + Y) = 0 := by rw [mul_add, hpx, hpy, zero_add]
  have hsp : (X + Y) * p = 0 := by rw [add_mul, hxp, hyp, zero_add]
  simp only [sq] at hp heq hsq
  have huv : U * V = 1 := by
    unfold U V
    rw [mul_add, add_mul, hp, hsp, mul_smul_comm, add_mul, hps, hsq,
      add_zero, zero_add, smul_smul, inv_mul_cancel₀ hr, one_smul, add_comm, sub_add_cancel]
  have hvu : V * U = 1 := by
    unfold V U
    rw [add_mul, mul_add, hp, hps, smul_mul_assoc, mul_add, hsp, hsq,
      add_zero, zero_add, smul_smul, inv_mul_cancel₀ hr, one_smul, add_comm, sub_add_cancel]
  have hxy : U * X = Y * U := by
    unfold U
    rw [add_mul, mul_add, hpx, hyp, zero_add, zero_add, add_mul, mul_add, heq, add_comm]
  refine ⟨U, V, huv, hvu, ?_, hcomm⟩
  rw [hxy, mul_assoc, huv, mul_one]

variable [CharZero k]

theorem D_circle_step {L R : A} {x y z u v w : k}
    (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R) (hRR : R ^ 2 = 1)
    (hc : x + y + z = 0) (hd : u + v + w = 0)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 = u ^ 2 + v ^ 2 + w ^ 2)
    (hn : (x + u) ^ 2 + (y + v) ^ 2 + (z + w) ^ 2 ≠ 0) :
    CircleSimilar L R (D L R x y z) (D L R u v w) := by
  have ha : D L R x y z * P k L = 0 := by rw [D_mul_P hL, hc, zero_smul]
  have hb : D L R u v w * P k L = 0 := by rw [D_mul_P hL, hd, zero_smul]
  have ha' : P k L * D L R x y z = 0 := by
    rw [(P_commute_R k hL (D_reverse hR x y z)).eq, ha]
  have hb' : P k L * D L R u v w = 0 := by
    rw [(P_commute_R k hL (D_reverse hR u v w)).eq, hb]
  have hs : x + u + (y + v) + (z + w) = 0 := by
    rw [show x + u + (y + v) + (z + w) = (x + y + z) + (u + v + w) by abel,
      hc, hd, zero_add]
  have hsD : D L R x y z + D L R u v w = D L R (x + u) (y + v) (z + w) := by
    simp only [D, add_smul]
    abel
  refine circle_step (P_sq k hL) ha' ha hb' hb ?_ ?_
    (div_ne_zero (mul_ne_zero (by norm_num : (3 : k) ≠ 0) hn) (by norm_num : (2 : k) ≠ 0)) ?_
  · rw [D_centered_sq hL hR hRR hc, D_centered_sq hL hR hRR hd, heq]
  · rw [hsD, D_centered_sq hL hR hRR hs]
  · intro C hl hr
    rw [hsD]
    have hp : Commute (P k L) C :=
      (((Commute.one_left C).add_left hl).add_left (hl.pow_left 2)).smul_left _
    exact hp.add_left (((hr.smul_left _).add_left ((hr.mul_left hl).smul_left _)).add_left
      ((hr.mul_left (hl.pow_left 2)).smul_left _))

/-- Every pair on a centered circle over an ordered field admits such a
similarity, including antipodal points and the circle of radius zero. -/
theorem D_circle [LinearOrder k] [IsStrictOrderedRing k] {L R : A} {x y z u v w : k}
    (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R) (hRR : R ^ 2 = 1)
    (hc : x + y + z = 0) (hd : u + v + w = 0)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 = u ^ 2 + v ^ 2 + w ^ 2) :
    CircleSimilar L R (D L R x y z) (D L R u v w) := by
  by_cases hn : (x + u) ^ 2 + (y + v) ^ 2 + (z + w) ^ 2 = 0
  · rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
      sq_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff] at hn
    obtain ⟨⟨hx, hy⟩, hz⟩ := hn
    refine ⟨W L, Winv k L, W_mul_Winv k hL, Winv_mul_W k hL, ?_, fun _ hl _ => W_commute hl⟩
    rw [W_conjugate_centered hL hR hc, neg_eq_iff_add_eq_zero]
    simp only [D]
    rw [show x • R + y • (R * L) + z • (R * L ^ 2) +
        (u • R + v • (R * L) + w • (R * L ^ 2)) =
        (x + u) • R + (y + v) • (R * L) + (z + w) • (R * L ^ 2) by
          simp only [add_smul]; abel, hx, hy, hz]
    simp
  · exact D_circle_step hL hR hRR hc hd heq hn

assert_kernel_only CircleSimilar.background
assert_kernel_only D_circle_step
assert_kernel_only D_circle

end TetraStereo.Combinatorics.SpinReturn.Triangle
