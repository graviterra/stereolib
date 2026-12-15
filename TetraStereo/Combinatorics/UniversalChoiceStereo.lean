import TetraStereo.Combinatorics.UniversalChoiceProgram
import TetraStereo.Combinatorics.UniversalGraph
import TetraStereo.Combinatorics.UniversalStereoDecide

/-! # Common algebraic witnesses for ring constraints and optional shells -/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
open HexagonCage
variable {I : Type} [DecidableEq I]

section Mixed
open UniversalStereo

def stereo (atoms : List I) (cs : List (Constraint I)) :=
  extract (coordinates atoms) (compile atoms cs)

theorem stereo_none (atoms : List I) (cs : List (Constraint I)) (full : ∀ i, i ∈ atoms) :
    stereo atoms cs = none ↔ ∀ p, ¬ Realizes cs p := by
  rw [stereo,extract_none (covers_coordinates atoms full),existence_iff atoms cs full,not_exists]

theorem stereo_verify (atoms : List I) (cs : List (Constraint I)) (full : ∀ i, i ∈ atoms)
    (r : Record (UniversalStereo.Coord I)) :
    verify (coordinates atoms) (compile atoms cs) r = true ↔
    r.map Prod.fst = coordinates atoms ∧ ∃ x, States r x ∧ Realizes cs (decode x) := by
  simp only [verify_iff (covers_coordinates atoms full),compile_iff atoms cs _ full]

theorem stereo_exact (atoms : List I) (cs : List (Constraint I)) (full : ∀ i, i ∈ atoms) :
    (∃ p, Realizes cs p) ↔ ∃ r, stereo atoms cs = some r ∧ (∃! x, States r x) ∧
      ∀ x, States r x → Realizes cs (decode x) ∧ ∀ i j, IsAlgebraic ℚ (decode x i j) := by
  rw [← existence_iff _ _ full,extract_exact (covers_coordinates atoms full)]
  simp only [stereo,compile_iff atoms cs _ full,Prod.forall]
  rfl
end Mixed

section Graph
variable (G : I → I → Prop) [DecidableRel G] (atoms : List I) (hands : List (Hand I))
  (capped : Bool) (full : ∀ i, i ∈ atoms)

def graph := extract (graphVars atoms) (graphFormula G atoms hands capped)

include full

theorem graph_none :
    graph G atoms hands capped = none ↔
    ¬ ∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H) := by
  rw [graph,extract_none (graphVars_full atoms full),graphFormula_sat_iff _ _ _ _ full]

theorem graph_exact :
    (∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H)) ↔
    ∃ r, graph G atoms hands capped = some r ∧ (∃! x, States r x) ∧
      ∀ x, States r x → Model G hands (sites x) ∧
        (capped = true → Completion G (sites x) (UniversalShell.caps (sites x) (rays x))) ∧
        ∀ i, IsAlgebraic ℚ (x i) := by
  constructor
  · intro h
    obtain ⟨r,e,u,ok⟩ := (extract_exact (graphVars_full atoms full) _).mp
      ((graphFormula_sat_iff G atoms hands capped full).mpr h)
    refine ⟨r,e,u,fun x hx => ?_⟩
    obtain ⟨hf,alg⟩ := ok x hx
    obtain ⟨m,v⟩ := (graphFormula_iff G atoms hands capped x full).mp hf
    exact ⟨m,fun b => (v b).completion m.inj,alg⟩
  rintro ⟨_,_,⟨x,hx,_⟩,ok⟩
  exact ⟨sites x,(ok x hx).1,fun b => ⟨_,(ok x hx).2.1 b⟩⟩
end Graph

assert_kernel_only stereo_none
assert_kernel_only stereo_verify
assert_kernel_only stereo_exact
assert_kernel_only graph_none
assert_kernel_only graph_exact
end TetraStereo.Combinatorics.Universal.Choice
