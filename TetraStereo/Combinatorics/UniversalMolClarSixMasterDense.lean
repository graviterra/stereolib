import TetraStereo.Combinatorics.UniversalMolClarSixMasterFresh

/-! # General upper probes near a real point
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


def Generic (S : Finset ℂ) := General fun i : S => i.val

variable {S T : Finset ℂ} {n : ℕ}

theorem generic_image {J : Type*} [Fintype J] {Z : J → ℂ} (g : General Z) :
    Generic (univ.image Z) := g.subset (Subset.refl _)

theorem Generic.restrict (g : Generic S) (u : T ⊆ S) : Generic T := by
  apply General.subset g
  simpa using u

theorem Generic.separate (g : Generic S) (u : 2*n ≤ S.card+1) : RealSection n S := by
  have a : S ⊆ univ.image (fun i : S => i.val) := by simp
  exact fun P Q p q _ _ => General.exclude g a u P Q p q

theorem extend_upper (g : Generic S) (z : ℂ) (h : z.im = 0) {r : ℝ} (p : 0 < r) :
    ∃ q : ℂ, q ∈ Metric.ball z r ∧ 0 < q.im ∧ q ∉ S ∧ Generic (insert q S) := by
  let Z := fun i : S => i.val
  let B := univ.image (digits Z)
  obtain ⟨x,u,l⟩ := fresh B z.re (half_pos p)
  obtain ⟨y,v,d⟩ := fresh (insert (x : ℂ) B) (r/4) (show 0 < r/4 by positivity)
  let q := Complex.mk x y
  have m : 0 < y := by linarith [(abs_lt.mp v).1]
  have f : General (more Z q) := extend g l d
  have e : univ.image (more Z q) = insert q S := by
    ext w
    constructor
    · intro a
      obtain ⟨(_|i),_,rfl⟩ := mem_image.mp a
      · exact mem_insert_self _ _
      exact mem_insert_of_mem i.property
    intro a
    rcases mem_insert.mp a with rfl|a
    · exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
    exact mem_image.mpr ⟨some ⟨w,a⟩,mem_univ _,rfl⟩
  refine ⟨q,?_,m,?_,e ▸ generic_image f⟩
  · rw [Metric.mem_ball,dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [q,Complex.sub_re,Complex.sub_im,h,sub_zero,abs_of_pos m]
    linarith [(abs_lt.mp v).2]
  intro a
  exact (show (none : Option S) ≠ some ⟨q,a⟩ by simp) (f.inj_points rfl)

assert_kernel_only extend_upper
end
end TetraStereo.Clar.Six.Master
