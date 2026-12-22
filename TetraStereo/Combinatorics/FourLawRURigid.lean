import TetraStereo.Combinatorics.FourLawRUMotion
import TetraStereo.Combinatorics.FourLawRUInterpolate

/-! A completed first block already distinguishes the ring. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
open Law Law.Spectral Law.Spectral.Select
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool}

theorem image_view {t c : ZMod p} {ht : t^2 = 1}
    (e : ones x = (ones y).map (motion ht c)) : x ∈ views y := by
  have m : y ∈ views x := by
    have nz : t ≠ 0 := by intro z; simp [z] at ht
    refine has_view.mpr ⟨c,Units.mk0 t nz,Or.inl ?_⟩
    funext a
    have v : motion ht c a ∈ ones x ↔ a ∈ ones y := by rw [e,mem_map']
    change y a = x (c + a*t)
    rw [mul_comm a]
    simp only [ones,mem_filter,mem_univ,true_and] at v
    exact Bool.eq_iff_iff.mpr v.symm
  exact Law.cap p x y (view_eq m _).symm

theorem rigid (hp : Odd p) (w : wt x = wt y) (nz : M (ones x) 0 ≠ 0)
    (even : Aligned x y)
    (e : ∀ i ≤ (p-1)/2, ∀ j ≤ (p-1)/2, entry (ones x) 1 i j = entry (ones y) 1 i j) :
    x ∈ views y := by
  have size : M (ones x) 0 = M (ones y) 0 := by
    rw [wt_card,wt_card,Nat.cast_inj] at w
    rw [zero_M,zero_M,w]
  obtain ⟨t,ht,c,h⟩ := place_set (MirrorBits.nonzero_two hp) size nz (fun i _ => even i) e
  apply image_view (ht := ht) (c := c)
  apply sets_equal
  obtain ⟨m,hm⟩ := hp
  exact fun n hn => h n (by omega)

assert_kernel_only rigid
#print axioms rigid
end
end TetraStereo.Four.Completion
