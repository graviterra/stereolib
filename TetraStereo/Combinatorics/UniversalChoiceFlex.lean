import TetraStereo.Combinatorics.UniversalChoiceCount
import TetraStereo.Combinatorics.UniversalEnergyTopology

/-! # Certifying constancy or a second algebraic point in the same component -/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
open Set

theorem constant_square {X : Type} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {a b : X} (ha : a ∈ s) (hb : b ∈ s)
    {g : X → ℝ} (c : ContinuousOn g s) (sq : ∀ t ∈ s, g a ^ 2 = g t ^ 2) :
    g a = g b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq b hb) with e | e
  · exact e
  have z : (0 : ℝ) ∈ g '' s := by
    rcases le_total (g a) 0 with h|h
    · exact hs.intermediate_value ha hb c ⟨h,by linarith only [h,e]⟩
    exact hs.intermediate_value hb ha c ⟨by linarith only [h,e],h⟩
  obtain ⟨t,ht,hz⟩ := z
  have u := sq t ht
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at u
  have h := eq_zero_of_pow_eq_zero u
  linarith only [h,e]

theorem sweep {s : Set (α → ℝ)} {x y} (path : JoinedIn s x y)
    (e : Expr α) {t : ℝ} (ht : t ∈ uIcc (e.eval x) (e.eval y)) :
    ∃ z, JoinedIn s x z ∧ e.eval z = t := by
  have h := (isPathConnected_pathComponentIn path.source_mem).isConnected.isPreconnected
  have hx := mem_pathComponentIn_self path.source_mem
  have hy : y ∈ pathComponentIn s x := path
  rw [uIcc_eq_union] at ht
  rcases ht with ht | ht
  · exact h.intermediate_value hx hy (Energy.continuous_eval e).continuousOn ht
  exact h.intermediate_value hy hx (Energy.continuous_eval e).continuousOn ht

variable [DecidableEq α]

def alternative (xs : List α) (f : Formula α) (r : Record α) (es : List (Expr α)) :=
  extract xs (contrast xs f r es)

variable [Fintype α] {xs : List α} {r s : Record α} {f : Formula α} {x : α → ℝ}
  (full : ∀ i, i ∈ xs) (tags : r.map Prod.fst = xs) (hx : States r x) (hf : f.Holds x)
  (es : List (Expr α))
include full tags hx hf

theorem alternative_none : alternative xs f r es = none ↔
    ∀ y, JoinedIn (domain f) x y → readings es x = readings es y := by
  simp only [alternative,extract_none full,Formula.Sat,contrast_iff full tags hx hf,
    not_exists,not_and,not_not]

theorem alternative_some (h : alternative xs f r es = some s) :
    verify xs f s = true ∧ ∃ y, States s y ∧ JoinedIn (domain f) x y ∧
      ∃ e ∈ es, e.eval x ≠ e.eval y ∧ ∀ t ∈ uIcc (e.eval x) (e.eval y),
        ∃ z, JoinedIn (domain f) x z ∧ e.eval z = t := by
  obtain ⟨ty,y,hy,hy'⟩ := extract_some full h
  obtain ⟨path,diff⟩ := (contrast_iff full tags hx hf es _).mp hy'
  simp only [readings,ne_eq,List.map_inj_left] at diff
  push Not at diff
  obtain ⟨e,he,ne⟩ := diff
  exact ⟨(verify_iff full _ _).mpr ⟨ty,y,hy,path.target_mem⟩,
    y,hy,path,e,he,ne,fun _ ht => sweep path e ht⟩

assert_kernel_only constant_square
assert_kernel_only sweep
assert_kernel_only alternative_none
assert_kernel_only alternative_some
end TetraStereo.Combinatorics.Universal.Choice
