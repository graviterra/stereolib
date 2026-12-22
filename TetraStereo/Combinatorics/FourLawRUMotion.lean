import TetraStereo.Combinatorics.FourLawRUCovariance

/-! Reconstruct the translation from the zero-index midpoint moment. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {A B : Finset F} {t : F}

def motion (ht : t^2 = 1) (c : F) : F ↪ F :=
  ⟨fun a => c + t*a,fun a b h => by
    have nz : t ≠ 0 := by intro e; simp [e] at ht
    exact mul_left_cancel₀ nz (add_left_cancel h)⟩

theorem moved (ht : t^2 = 1) (c : F) (B : Finset F) (i : ℕ) :
    U (B.map (motion ht c)) i 0 = U B i 0 ∧
    U (B.map (motion ht c)) i 1 = t * U B i 1 + 2*c * U B i 0 := by
  have shift (a b : F) : (motion ht c a - motion ht c b)^(2*i) = (a-b)^(2*i) := by
    have e : motion ht c a - motion ht c b = t*(a-b) := by
      change c+t*a-(c+t*b)=_
      ring
    rw [e,mul_pow,pow_mul,ht,one_pow,one_mul]
  simp only [U,sum_product,sum_map,shift,pow_zero,pow_one,mul_one,mul_sum,← sum_add_distrib]
  refine ⟨trivial,sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_⟩
  change (a-b)^(2*i) * ((c+t*a)+(c+t*b)) = _
  ring

theorem mass (B : Finset F) : U B 0 0 = M B 0 ^ 2 := by
  simp [U,zero_M,sq]

theorem place_set {k : ℕ} (two : (2:F) ≠ 0) (size : M A 0 = M B 0) (nz : M A 0 ≠ 0)
    (even : ∀ i ≤ k, U A i 0 = U B i 0)
    (e : ∀ i ≤ k, ∀ j ≤ k, entry A 1 i j = entry B 1 i j) :
    ∃ (t : F) (ht : t^2 = 1) (c : F), ∀ n ≤ 2*k, M A n = M (B.map (motion ht c)) n := by
  obtain ⟨t,ht,h⟩ := orientation two even e
  have m : U A 0 0 ≠ 0 := by rw [mass]; exact pow_ne_zero _ nz
  let c := (U A 0 1 - t * U B 0 1) / (2 * U A 0 0)
  have ce : c * (2 * U A 0 0) = U A 0 1 - t * U B 0 1 :=
    div_mul_cancel₀ _ (mul_ne_zero two m)
  refine ⟨t,ht,c,powers_equal two ?_ nz ?_ ?_⟩
  · rw [size,zero_M,zero_M,card_map]
  · intro i hi
    rw [(moved ht c B i).1,even i hi]
  intro i hi
  have q := h i hi
  rw [V,V,← even 0 (Nat.zero_le _),← even i hi] at q
  rw [(moved ht c B i).2,← even i hi]
  apply mul_left_cancel₀ m
  linear_combination q - U A i 0 * ce

assert_kernel_only moved
assert_kernel_only place_set
end
end TetraStereo.Four.Completion
