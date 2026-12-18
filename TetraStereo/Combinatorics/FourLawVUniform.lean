import TetraStereo.Combinatorics.FourLawVOrbit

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

omit [NeZero n] in
theorem faithfully (u : Mount n) : Function.Injective (fun x => place x u) := by
  intro v w h
  funext i
  obtain ⟨j,rfl⟩ := (gridPerm u.2 u.1).surjective i
  exact congrFun h j

theorem uniform (x : ZMod n → Bool) (u : Mount n) :
    freq univ (place x) (place x u) = freq univ (place x) x := by
  let g := fun m : Mount n => slide m u
  have inj : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (u.1*a,b+u.2*a.val) = (u.1*c,d+u.2*c.val) at h
    have ac := mul_left_cancel (congrArg Prod.fst h : u.1*a = u.1*c)
    subst c
    simp only [Prod.mk.injEq,add_left_inj,true_and] at h
    rw [h]
  have sur := Finite.surjective_of_injective inj
  symm
  apply card_bij (fun m _ => g m)
  · intro m hm
    simp only [mem_filter,mem_univ,true_and] at hm ⊢
    exact (change m u x).symm.trans (congrArg (fun w => place w u) hm)
  · exact fun _ _ _ _ e => inj e
  intro i hi
  obtain ⟨j,rfl⟩ := sur i
  simp only [mem_filter,mem_univ,true_and] at hi
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,faithfully u ((change j u x).trans hi)⟩,rfl⟩

theorem multiplicity (x : ZMod n → Bool) : 0 < (freq univ (place x) x : ℝ) := by
  have h : x ∈ printed x := mem_image.mpr ⟨(1,0),mem_univ _,by
    funext i;simp [place,step]⟩
  exact_mod_cast (hits _ _ _).mpr h

theorem rooted (x : ZMod n → Bool) (f : Scalar n) :
    total (fun z => raw 0 z * f z) x =
      (freq univ (place x) x : ℝ) * ∑ z ∈ blocks x, f z := by
  rw [total,regroup univ (place x) (fun z => raw 0 z * f z),mul_sum]
  rw [← sum_subset (subset_univ (blocks x)) (by
    intro z _ hz
    by_cases h : z ∈ printed x
    · have e : z 0 ≠ true := fun e => hz (mem_filter.mpr ⟨h,e⟩)
      simp [raw,e]
    have e : freq univ (place x) z = 0 :=
      Nat.eq_zero_of_not_pos (mt (hits _ _ _).mp h)
    simp [e])]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨⟨m,rfl⟩,hm⟩ := blocks_spec.mp hz
  rw [uniform]
  simp [raw,hm]

assert_kernel_only rooted

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
