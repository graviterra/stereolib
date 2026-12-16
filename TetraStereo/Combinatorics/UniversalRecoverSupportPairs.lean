import TetraStereo.Combinatorics.UniversalRecoverMoments

/-! # A sparse support certificate for all the divisor energies of a pair of words -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic.Collision.Full
open Finset

/-- Count pairs with equal residues. The expression on the right evaluates
only on the support, including both orientations and the diagonal. -/
theorem pairs {n g : ℕ} [NeZero n] (x : ℕ → Bool) (h : g ∣ n) :
    mom (Defect.register n x) g =
      let s := (range n).filter fun j => x j = true
      ∑ i ∈ s, (s.filter fun j => j % g = i % g).card := by
  let s := (range n).filter fun j => x j = true
  let f : ℕ → Fin g := fun j => ⟨j % g, Nat.mod_lt _ (Nat.pos_of_dvd_of_pos h (NeZero.pos n))⟩
  have fiber (i : Fin g) :
      counts (Defect.register n x) g i = (s.filter (fun j => f j = i)).card := by
    simp only [s, filter_filter, Fin.ext_iff, f]
    refine card_bij (fun j _ => j.val) ?_ ?_ ?_
    · exact fun j hj => mem_filter.mpr ⟨mem_range.mpr j.val_lt,(mem_filter.mp hj).2⟩
    · exact fun _ _ _ _ eq => ZMod.val_injective n eq
    intro j hj
    obtain ⟨r,b⟩ := mem_filter.mp hj
    have e : (j : ZMod n).val = j := ZMod.val_natCast_of_lt (mem_range.mp r)
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simpa [Defect.register,e]⟩,e⟩
  dsimp only
  rw [← sum_fiberwise' s f (fun i => (s.filter (fun j => j % g = i.val)).card)]
  unfold mom
  apply sum_congr rfl
  intro i _
  rw [fiber, sum_const, smul_eq_mul, pow_two]
  simp only [f,Fin.ext_iff]

assert_kernel_only pairs

end Intrinsic.Collision.Full
end TetraStereo.Combinatorics.Universal.Recover
