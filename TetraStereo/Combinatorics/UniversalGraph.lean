import TetraStereo.Combinatorics.UniversalCarbon
import TetraStereo.Combinatorics.UniversalShellCompile

/-!
# A single existential formula for the complete finite graph

A variable is indexed by a carbon label, a choice of its position or one
of its four shell rays, and a spatial coordinate. Every occurrence of an
atom uses the same coordinates, even across different rings. The shell
equations use the carbon positions from the very same assignment.
No graph cover or minimum degree is assumed.
-/

namespace TetraStereo.Combinatorics.Universal

open HexagonStrip HexagonCage

abbrev Coord (I : Type) := I × Option (Fin 4) × Fin 3

variable {I : Type}

/-- Enumerate all coordinates. Position variables have tag `none`. -/
def graphVars (atoms : List I) : List (Coord I) :=
  atoms.flatMap fun i =>
    (none :: (List.finRange 4).map some).flatMap fun k =>
      (List.finRange 3).map fun j => (i,k,j)

theorem graphVars_full (atoms : List I) (full : ∀ i, i ∈ atoms) :
    ∀ z : Coord I, z ∈ graphVars atoms := by
  rintro ⟨i,k,j⟩
  refine List.mem_flatMap.mpr ⟨i,full i,List.mem_flatMap.mpr ⟨k,?_,?_⟩⟩
  · cases k <;> simp
  exact List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩

def siteVec (i : I) : Vec (Coord I) := fun j => .var (i,none,j)

def rayVec (i : I) (k : Fin 4) : Vec (Coord I) := fun j => .var (i,some k,j)

noncomputable def sites (ρ : Coord I → ℝ) (i : I) : V := Vec.realize ρ (siteVec i)
noncomputable def rays (ρ : Coord I → ℝ) (i : I) (k : Fin 4) : V := Vec.realize ρ (rayVec i k)

noncomputable def assignment (p : I → V) (r : UniversalShell.Rays I) : Coord I → ℝ
  | (i,none,j) => p i j
  | (i,some k,j) => r i k j

@[simp] theorem sites_assignment (p : I → V) (r : UniversalShell.Rays I) :
    sites (assignment p r) = p := by
  funext i; ext j; rfl

@[simp] theorem rays_assignment (p : I → V) (r : UniversalShell.Rays I) :
    rays (assignment p r) = r := by
  funext i k; ext j; rfl

variable (G : I → I → Prop) [DecidableEq I] [DecidableRel G]
  (atoms : List I) (hands : List (Hand I)) (capped : Bool)

def graphFormula : Formula (Coord I) :=
  let carbon := UniversalCarbon.compile G atoms hands siteVec
  if capped then .and carbon (UniversalShell.compile G atoms siteVec rayVec) else carbon

theorem graphFormula_iff (ρ : Coord I → ℝ) (full : ∀ i, i ∈ atoms) :
    (graphFormula G atoms hands capped).Holds ρ ↔
      Model G hands (sites ρ) ∧ (capped = true → UniversalShell.Valid G (sites ρ) (rays ρ)) := by
  cases capped <;> simp [graphFormula,UniversalCarbon.compile_iff G atoms hands siteVec ρ full,
    UniversalShell.compile_iff G atoms siteVec rayVec ρ full] <;> rfl

/-- A solution of the combined system yields a simultaneous carbon
placement and, when requested, an actual full hydrogen completion.
In the reverse direction every admissible completion supplies rays. -/
theorem graphFormula_sat_iff (full : ∀ i, i ∈ atoms) :
    (graphFormula G atoms hands capped).Sat ↔
      ∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H) := by
  constructor
  · rintro ⟨ρ,h⟩
    obtain ⟨m,v⟩ := (graphFormula_iff G atoms hands capped ρ full).mp h
    exact ⟨sites ρ,m,fun b => ⟨_,(v b).completion m.inj⟩⟩
  rintro ⟨p,m,h⟩
  have hr : ∃ r, capped = true → UniversalShell.Valid G p r := by
    by_cases he : capped = true
    · obtain ⟨r,v⟩ := (UniversalShell.completion_iff m).mp (h he)
      exact ⟨r,fun _ => v⟩
    exact ⟨fun _ _ => 0,fun e => (he e).elim⟩
  obtain ⟨r,v⟩ := hr
  refine ⟨assignment p r,(graphFormula_iff G atoms hands capped _ full).mpr ?_⟩
  rw [sites_assignment,rays_assignment]
  exact ⟨m,v⟩

assert_kernel_only graphVars_full
assert_kernel_only graphFormula_iff
assert_kernel_only graphFormula_sat_iff

end TetraStereo.Combinatorics.Universal
