import TetraStereo.Combinatorics.UniversalDesignTable

/-!
# Separate algebraic drawings at exactly the same design

Pin every algebraic design coordinate by its root description before
extracting the next drawing. No conversion to rationals is needed.
This also answers unobserved words at the chosen design.
-/
namespace TetraStereo.Combinatorics.Universal.Design
open Choice Choice.Orbit.Cut HexagonCage.Runtime Work
variable {X P W : Type} [DecidableEq X] [DecidableEq P]
  (xs : List X) (ps : List P) (ws : List W) (F : Family X P W)
  (D : Formula P) (T : Table W) (r : Record P) (w : W)

def fixed := ((bindings r).rename Sum.inr).and (F w)

def draw :=
  ((bindingsM r).next (renameFM Sum.inr)).next fun b =>
    (unitOp (b.and (F w))).next (produceM (names xs ps))

theorem draw_spec :
    (draw xs ps F r w).out = extract (names xs ps) (fixed F r w) ∧
    (draw xs ps F r w).steps = bindingsCost r + formulaNodes (bindings r) + 1 +
      (1 + produceCost (names xs ps) (fixed F r w) + 1) + 1 := by
  simp only [draw,unitOp,Meter.next,bindingsM_out,bindingsM_steps,renameFM_out,
    renameFM_steps,produceM_out,produceM_steps,fixed,extract,and_self]

omit [DecidableEq X] [DecidableEq P] in
theorem fixed_iff (a : X ⊕ P → ℝ) :
    (fixed F r w).Holds a ↔ States r (a ∘ Sum.inr) ∧ (F w).Holds a := by
  rw [fixed,Formula.Holds,Formula.holds_rename,bindings_iff]

omit [DecidableEq X] [DecidableEq P] in
theorem fixed_sat {u : P → ℝ} (hr : States r u)
    (unique : ∀ v, States r v → v = u) :
    (fixed F r w).Sat ↔ possible F u w := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨h,ok⟩ := (fixed_iff F r w a).mp ha
    have e : Sum.elim (a ∘ Sum.inl) u = a := by
      funext j
      cases j with
      | inl => rfl
      | inr k => exact (congrFun (unique _ h) k).symm
    exact ⟨_,e.symm ▸ ok⟩
  exact fun ⟨x,h⟩ => ⟨Sum.elim x u,(fixed_iff F r w _).mpr ⟨hr,h⟩⟩

variable {xs ps ws} (hx : ∀ i, i ∈ xs) (hp : ∀ i, i ∈ ps) (hw : ∀ i, i ∈ ws)
include hx hp

omit [DecidableEq X] [DecidableEq P] in
theorem names_full : ∀ i, i ∈ names xs ps := by
  rintro (i|j) <;> simp [names,hx,hp]

theorem draw_iff {u : P → ℝ} (hr : States r u) (unique : ∀ v, States r v → v = u) :
    (draw xs ps F r w).out = none ↔ ¬possible F u w := by
  rw [(draw_spec xs ps F r w).1,extract_none (names_full hx hp),fixed_sat F r w hr unique]

theorem draw_exact {u : P → ℝ} (unique : ∀ v, States r v → v = u)
    {s} (hs : (draw xs ps F r w).out = some s) :
    (∃! a, States s a) ∧ ∀ a, States s a → a ∘ Sum.inr = u ∧
      (F w).Holds a ∧ ∀ j, IsAlgebraic ℚ (a j) := by
  rw [(draw_spec xs ps F r w).1] at hs
  obtain ⟨_,x,_,ok⟩ := extract_some (names_full hx hp) hs
  obtain ⟨s',e,hs',good⟩ := (extract_exact (names_full hx hp) (fixed F r w)).mp ⟨x,ok⟩
  cases Option.some.inj (e.symm.trans hs)
  refine ⟨hs',fun a ha => ?_⟩
  obtain ⟨h,alg⟩ := good a ha
  obtain ⟨hu,yes⟩ := (fixed_iff F r w a).mp h
  exact ⟨unique _ hu,yes,alg⟩

include hw in
theorem joint (solved : (solve xs ps ws F D T).out = some r) :
    ∃ u, States r u ∧ fits F D T u ∧ (∀ i, IsAlgebraic ℚ (u i)) ∧
      ∀ w, ((draw xs ps F r w).out = none ↔ ¬ possible F u w) ∧
        ∀ s, (draw xs ps F r w).out = some s →
          (∃! a, States s a) ∧ ∀ a, States s a → a ∘ Sum.inr = u ∧
            (F w).Holds a ∧ ∀ j, IsAlgebraic ℚ (a j) := by
  have fe : ∃ u, fits F D T u := by
    by_contra h
    have := (reject_iff F D T hx hp hw).mpr h
    simp [solved] at this
  obtain ⟨s,e,⟨u,hu,un⟩,good⟩ := (design_iff F D T hx hp hw).mp fe
  cases Option.some.inj (e.symm.trans solved)
  exact ⟨u,hu,(good u hu).1,(good u hu).2,fun i =>
    ⟨draw_iff F _ i hx hp hu un, fun _ hs => draw_exact F _ i hx hp un hs⟩⟩

assert_kernel_only draw_spec
assert_kernel_only fixed_sat
assert_kernel_only draw_iff
assert_kernel_only draw_exact
assert_kernel_only joint
end TetraStereo.Combinatorics.Universal.Design
