import TetraStereo.Combinatorics.UniversalCellMinima
import TetraStereo.Combinatorics.UniversalCellThresholdMeter
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Finitely many directed rises between relative local minima

There may be continuously many minimizing points. The conclusion
concerns distinct scalar energy differences, without any isolation,
differentiability, or compactness hypothesis.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Energy Energy.Scale Work HexagonCage.Runtime Set

variable {α : Type} [DecidableEq α] (xs : List α) (D : Formula α) (p : Potential α)

def wellBodyM (f : Formula (α ⊕ Unit)) :=
  let build := (renameFM (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl) f).localOp fun g =>
    (Formula.lt (.var (.inl ())) (.var (.inr (.inr ())))).and g
  let earlier := build.next (someFM [()] (.inr ()))
  ((earlier.next (limitFM xs ())).localOp fun g => f.and g.not).next (someFM xs ())

def wellsM := (levelFamilyM D p).next (wellBodyM xs)

def wellsCost :=
  let f := levelFamily D p
  let lo := formulaNodes f + 1 + someCost [()] (strictBody f) + 1
  let all := lo + limitCost xs (strictLevel f) + 1 + 1 +
    someCost xs (f.and (limitF xs () (strictLevel f)).not) + 1
  levelFamilyCost D p + all + 1

theorem wellsM_spec :
    (wellsM xs D p).out = wells xs D p ∧ (wellsM xs D p).steps = wellsCost xs D p := by
  simp only [wellsM,wellBodyM,Meter.next,Meter.localOp,levelFamilyM_out,levelFamilyM_steps,
    limitFM_steps,limitFM_out,someFM_steps,someFM_out,renameFM_out,renameFM_steps,
    wellsCost,wells,strictLevel,strictBody,and_self]

def well (x : α → ℝ) := x ∈ region D p ∧ IsLocalMinOn p.val (region D p) x

def rises := {d : ℝ | ∃ x y, well D p x ∧ well D p y ∧ (ceilings D p x y).Nonempty ∧
  d = barrier D p x y - p.val x}

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem finite_rises :
    (rises D p).Finite ∧ ∀ d ∈ rises D p, IsAlgebraic ℚ d := by
  let M := minValues (region D p) p.val
  let H := ray (heights D p xs)
  have hm := wells_finite xs D p full
  have hh := finite_landscape D p xs full
  have sub : rises D p ⊆ (fun v : ℝ × ℝ => v.1 - v.2) '' ((M ∪ H) ×ˢ M) := by
    rintro _ ⟨x,y,hx,hy,ne,rfl⟩
    have ux : p.val x ∈ M := ⟨x,hx.1,rfl,hx.2⟩
    have uy : p.val y ∈ M := ⟨y,hy.1,rfl,hy.2⟩
    refine ⟨(barrier D p x y,p.val x),⟨?_,ux⟩,rfl⟩
    rcases barrier_dichotomy D p x y xs full ne with h | h
    · left
      change barrier D p x y ∈ M
      rw [h]
      rcases max_choice (p.val x) (p.val y) with eq|eq <;> rwa [eq]
    exact Or.inr h.2.1
  refine ⟨((((hm.1.union hh.1).prod hm.1).image _).subset sub),?_⟩
  intro d hd
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := sub hd
  have ea : IsAlgebraic ℚ a := ha.elim (hm.2.2 a) fun h => (hh.2.2.2.2 a h).2
  exact ea.sub (hm.2.2 b hb)

assert_kernel_only wellsM_spec
assert_kernel_only finite_rises
end TetraStereo.Combinatorics.Universal.Cell
