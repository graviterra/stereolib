import TetraStereo.Combinatorics.FourLawVUniform

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}

variable {b : ZMod n → Bool}

def missing (b z : ZMod n → Bool) : ℝ :=
  ∑ i ∈ ones b, (1 - raw i z)

theorem missing_cost (b : ZMod n → Bool) : Order raw 1 (missing b) :=
  Order.sum' (ones b) (f := fun i w => 1 - raw i w)
    (fun i => ((Order.const _).raise (by decide)).sub (.point i))

theorem missing_eq (b z : ZMod n → Bool) :
    missing b z = ((ones b \ ones z).card : ℝ) := by
  have e : ones b \ ones z = (ones b).filter fun i => z i ≠ true := by
    ext i;simp [ones]
  rw [e,missing,← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  cases h : z i <;> simp [raw,h]

theorem missing_self (b : ZMod n → Bool) : missing b b = 0 := by simp [missing_eq]

theorem apart (w : wt b = wt y) (ne : b ≠ y) : 1 ≤ missing b y := by
  rw [missing_eq]
  have h : ¬ ones b ⊆ ones y := by
    intro h
    rw [wt_card,wt_card] at w
    have e := eq_of_subset_of_card_le h (le_of_eq (by exact_mod_cast w.symm))
    apply ne
    funext i
    have t : b i = true ↔ y i = true := by
      simpa [ones] using (show i ∈ ones b ↔ i ∈ ones y from e ▸ Iff.rfl)
    exact Bool.eq_iff_iff.mpr t
  exact_mod_cast card_pos.mpr (sdiff_nonempty.mpr h)

theorem bound (b0 : b 0 = true) (z0 : y 0 = true) :
    missing b y ≤ wt b - 1 := by
  have s : ones b \ ones y ⊆ (ones b).erase 0 := by
    intro i hi
    obtain ⟨hb,hy⟩ := mem_sdiff.mp hi
    exact mem_erase.mpr ⟨by rintro rfl;exact hy (by simp [ones,z0]),hb⟩
  have h := card_le_card s
  have z : 0 ∈ ones b := by simp [ones,b0]
  rw [card_erase_of_mem z] at h
  have a : 0 < (ones b).card := card_pos.mpr ⟨0,z⟩
  rw [missing_eq,wt_card,le_sub_iff_add_le]
  exact_mod_cast (show (ones b \ ones y).card + 1 ≤ (ones b).card by omega)

assert_kernel_only apart

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
