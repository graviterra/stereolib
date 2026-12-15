import TetraStereo.Combinatorics.UniversalBinaryReadings
import TetraStereo.Combinatorics.UniversalMeterDecide

/-!
# Eliminate real coordinates before seeing any topology or measurement

A sparse list of possible keys may be chosen in advance, or the complete
table may be used. The latter is a function of the list of atom labels
alone. Predicates for absent measurements are disabled by the input.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open UniversalStereo UniversalCarbon HexagonStrip

variable {I : Type} [DecidableEq I]

def hidden (atoms : List I) : List (Name I) := (coordinates atoms).map Sum.inl

def program (atoms : List I) (ks : List (Constraint I)) : Formula (Name I) :=
  project (hidden atoms) (frame atoms ks)

theorem program_iff (atoms : List I) (ks cs : List (Constraint I))
    (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks)
    (ρ : Name I → ℝ) (input : ∀ i, ρ (.inr i) = (data cs i : ℝ)) :
    (program atoms ks).Holds ρ ↔ ∃ p, Realizes cs p := by
  rw [program,project_iff]
  constructor
  · rintro ⟨σ,agree,ok⟩
    have inp (i : Pin I) : σ (.inr i) = (data cs i : ℝ) :=
      (agree _ (by simp [hidden])).trans (input i)
    exact ⟨_,(frame_iff atoms ks cs full cover σ inp).mp ok⟩
  rintro ⟨p,h⟩
  let σ : Name I → ℝ := Sum.elim (encode p) (fun i => data cs i)
  refine ⟨σ,?_,(frame_iff atoms ks cs full cover σ (fun _ => rfl)).mpr ?_⟩
  · rintro (x|i) hn
    · exact (hn (List.mem_map.mpr ⟨x,covers_coordinates _ full x,rfl⟩)).elim
    exact (input i).symm
  · have read : (fun i => Vec.realize σ (atom i)) = p := by funext i; ext j; rfl
    rwa [read]

def pins (cs : List (Constraint I)) : Name I → ℚ := Sum.elim (fun _ => 0) (data cs)

def universal (atoms : List I) := program atoms (table atoms)

theorem universal_iff (atoms : List I) (full : ∀ i, i ∈ atoms) (cs : List (Constraint I)) :
    (universal atoms).check (pins cs) = true ↔ ∃ p, Realizes cs p := by
  rw [Formula.check_iff]
  exact program_iff atoms (table atoms) cs full (fun c _ => in_table atoms full c) _
    (fun _ => rfl)

def precompute (atoms : List I) (ks : List (Constraint I)) :=
  Work.projectM (hidden atoms) (frame atoms ks)

theorem precompute_spec (atoms : List I) (ks : List (Constraint I)) :
    (precompute atoms ks).out = program atoms ks ∧
    (precompute atoms ks).steps = Work.stages (hidden atoms) (frame atoms ks) :=
  ⟨Work.projectM_out ..,Work.projectM_steps ..⟩

assert_kernel_only program_iff
assert_kernel_only universal_iff
assert_kernel_only precompute_spec
end TetraStereo.Combinatorics.Universal.Binary
