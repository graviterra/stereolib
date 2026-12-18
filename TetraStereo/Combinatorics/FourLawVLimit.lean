import TetraStereo.Combinatorics.FourLawVSum

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable [Fact p.Prime] {u : (ZMod p)ˣ} {s : AddChar (ZMod p) ℂ}
local notation "S" => (Fintype.card (Cyc u) : ℝ)
local notation "R" => ((p:ℝ) - S)
local notation "B" => (univ.erase (0 : ZMod p))

theorem origin (u : (ZMod p)ˣ) (s : AddChar (ZMod p) ℂ) :
    wave u s 0 = (Fintype.card (Cyc u) : ℂ) := by simp [wave]

variable (u) in
theorem rest (hs : s ≠ 0) :
    ∑ z ∈ B, ‖wave u s z‖ ^ 2 = S * R := by
  have e := energy u hs
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod p)),origin,Complex.norm_natCast] at e
  linarith

theorem constant (h : Cyc u) (s : AddChar (ZMod p) ℂ) (z : ZMod p) :
    wave u s (z * h.val.val) = wave u s z := by
  unfold wave
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  exact sum_congr rfl fun g _ => by rw [action,action,mul_assoc];rfl

variable (u) in
theorem bound (hs : s ≠ 0) (z : ZMod p) (hz : z ≠ 0) :
    ‖wave u s z‖ ^ 2 ≤ R := by
  let f := fun h : Cyc u => z * h.val.val
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (Units.ext (mul_left_cancel₀ hz e))
  have sub : univ.image f ⊆ B := by
    intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨mul_ne_zero hz i.val.ne_zero,mem_univ _⟩
  have e := sum_le_sum_of_subset_of_nonneg (f := fun a => ‖wave u s a‖ ^ 2)
    sub (fun _ _ _ => sq_nonneg _)
  rw [rest u hs,sum_image inj.injOn] at e
  simp only [f,constant,sum_const,card_univ,nsmul_eq_mul] at e
  exact le_of_mul_le_mul_left e (by positivity : 0 < S)

assert_kernel_only bound

end Closing
end Spectral

end Law

end
end TetraStereo.Four
