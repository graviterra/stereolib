import TetraStereo.Combinatorics.UniversalCellTowerBehaviour
import TetraStereo.Combinatorics.UniversalCellTopologyRefine
import TetraStereo.Combinatorics.UniversalCellProfile

/-!
# A single realizable sign profile lifts a connected base

Each target point witnesses nonemptiness of all its prefixes. In
particular we do not need to split the base by which *other* profiles
occur, or require fixed degree and multiplicity of the roots.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Set

variable {σ : Type} (f : Formula (Option σ)) (B : Set (σ → ℝ))

def sectionAt (l : List (Expr (Option σ))) (z : Option σ → ℝ) (x : σ → ℝ) :=
  {t : ℝ | signs l (above x t) = signs l z}

theorem sweep (z : Option σ → ℝ)
    (ok : ∀ x ∈ B, (sectionAt (tower f) z x).Nonempty)
    (l r : List (Expr (Option σ))) (h : tower f = l ++ r)
    (prev : Fibres B (sectionAt l z)) : Fibres B (sectionAt (tower f) z) := by
  induction r generalizing l with
  | nil => simpa [h] using prev
  | cons e r ih =>
    have step := tower_behaviour f h prev (fun _ _ _ ht _ _ _ hu => Eq.trans ht (Eq.symm hu))
    have next : tower f = (l ++ [e]) ++ r := by simpa using h
    apply ih _ next
    have eq (x : σ → ℝ) :
        sectionAt (l ++ [e]) z x =
          slice (sectionAt l z) (fun y t => e.eval (above y t)) (sign (e.eval z)) x := by
      ext t
      simp [sectionAt,slice,signs_eq_iff,or_imp,forall_and]
    have ne (x : σ → ℝ) (hx : x ∈ B) : (sectionAt (l ++ [e]) z x).Nonempty := by
      obtain ⟨u,hu⟩ := ok x hx
      exact ⟨u,signs_eq_iff.mpr fun g hg =>
        signs_eq_iff.mp hu g (by rw [next]; exact List.mem_append_left _ hg)⟩
    exact (prev.refine (f := fun y t => e.eval (above y t)) (continuous_chart e) step (sign (e.eval z))
      (fun x hx => (eq x) ▸ ne x hx)).congr (fun x _ => (eq x).symm)

theorem profile_fibres (w : List ℤ)
    (ok : ∀ x ∈ B, ∃ t, signs (tower f) (above x t) = w) :
    Fibres B (fun x => {t | signs (tower f) (above x t) = w}) := by
  rcases B.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · exact (fibres_univ B).congr (by simp [h])
  obtain ⟨t,rfl⟩ := ok x hx
  apply sweep f B (above x t) ok [] (tower f) rfl
  exact (fibres_univ B).congr (by simp [sectionAt,signs])

theorem lift_connected (w : List ℤ)
    (ok : ∀ x ∈ B, ∃ t, signs (tower f) (above x t) = w) (hc : IsPreconnected B) :
    IsPreconnected {z | z ∘ some ∈ B ∧ signs (tower f) z = w} := by
  have hp := ((profile_fibres f B w ok).preconnected hc).image _ continuous_above.continuousOn
  convert hp using 1
  ext z
  constructor
  · rintro ⟨hz,hw⟩
    exact ⟨(z ∘ some,z none),⟨hz,by simpa using hw⟩,above_eta z⟩
  rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
  exact ⟨hx,ht⟩

assert_kernel_only sweep
assert_kernel_only profile_fibres
assert_kernel_only lift_connected
end TetraStereo.Combinatorics.Universal.Cell
