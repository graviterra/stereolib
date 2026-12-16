import TetraStereo.Combinatorics.FourLawPGlobal

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

/-- Autocorrelation is insensitive to reflecting a binary word. -/
theorem mirror_two (x : ZMod n → Bool) (L : List (ZMod n)) (h : L.length ≤ 2) :
    trans L x = trans L (fun i => x (-i)) := by
  match L with
  | [] => simp [trans,product]
  | [i] =>
    let e : Equiv.Perm (ZMod n) :=
      ⟨fun a => -a-i-i,fun a => -a-i-i,by intro a;dsimp;ring,by intro a;dsimp;ring⟩
    refine Fintype.sum_equiv e _ _ fun a => ?_
    simp [e,product,step,sub_eq_add_neg,add_assoc,add_comm i a]
  | [i,j] =>
    let e : Equiv.Perm (ZMod n) :=
      ⟨fun a => -a-i-j,fun a => -a-i-j,by intro a;dsimp;ring,by intro a;dsimp;ring⟩
    refine Fintype.sum_equiv e _ _ fun a => ?_
    have hi : -(e a+i) = a+j := by change -(-a-i-j+i) = _;abel
    have hj : -(e a+j) = a+i := by change -(-a-i-j+j) = _;abel
    simp only [product,step,mul_one,hi,hj,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  | _::_::_::_ => simp at h;omega

/-- The registered first stage really needs three positions at every
prime ≥ 7. In fact the two-point obstruction works in every length ≥ 7. -/
theorem inner_lower (hn : 7 ≤ n) : ¬ TranslationBound n 2 := by
  let x : ZMod n → Bool := fun i => decide (i = 0 ∨ i = 1 ∨ i = 3)
  intro h
  obtain ⟨a,ha⟩ := h x _ (mirror_two x)
  have keep (i : ZMod n) (hi : i = 0 ∨ i = 1 ∨ i = 3) :
      -a = i ∨ -a = 1+i ∨ -a = 3+i := by
    have e : x (-(a+i)) = true := by
      have g := congrFun ha i
      simp only [step,mul_one] at g
      rw [← g]; exact decide_eq_true hi
    simp only [x,decide_eq_true_eq,neg_add_rev,← sub_eq_neg_add,
      sub_eq_iff_eq_add,zero_add] at e
    exact e
  have small (a b : ℕ) (ha : a ≤ 6) (hb : b ≤ 6) (he : (a : ZMod n) = b) : a = b := by
    have := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (by omega : a < n),ZMod.val_natCast_of_lt (by omega : b < n)] at this
  have h0 := keep 0 (by simp)
  have h1 := keep 1 (by simp)
  have h3 := keep 3 (by simp)
  simp only [add_zero] at h0
  rcases h0 with e|e|e <;> rw [e] at h1 h3
  · rcases h1 with g|g|g
    · exact absurd (small 0 1 (by decide) (by decide) (by norm_num at g ⊢;assumption)) (by decide)
    · exact absurd (small 0 2 (by decide) (by decide) (by norm_num at g ⊢;assumption)) (by decide)
    · exact absurd (small 0 4 (by decide) (by decide) (by norm_num at g ⊢;assumption)) (by decide)
  · rcases h3 with g|g|g
    · exact absurd (small 1 3 (by decide) (by decide) (by norm_num at g ⊢;assumption)) (by decide)
    · exact absurd (small 1 4 (by decide) (by decide) (by norm_num at g ⊢;assumption)) (by decide)
    · exact absurd (small 1 6 (by decide) (by decide) (by norm_num at g ⊢;assumption)) (by decide)
  rcases h1 with g|g|g
  · exact absurd (small 3 1 (by decide) (by decide) (by norm_num at g ⊢;assumption)) (by decide)
  · exact absurd (small 3 2 (by decide) (by decide) (by norm_num at g ⊢;assumption)) (by decide)
  · exact absurd (small 3 4 (by decide) (by decide) (by norm_num at g ⊢;assumption)) (by decide)

assert_kernel_only inner_lower

end Spectral

end Law

end
end TetraStereo.Four
