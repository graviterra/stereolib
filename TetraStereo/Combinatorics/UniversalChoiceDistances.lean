import TetraStereo.Combinatorics.UniversalChoiceFlex
import TetraStereo.Combinatorics.UniversalShape
import TetraStereo.Combinatorics.UniversalAtlasSenseRigid

/-! # On a single path component distances alone detect every shape change

This is a constancy test on the entire component. Two individual
mirror images with matching distances need not be properly congruent.
A path between them that changes a signed volume must change a distance
somewhere, even when all endpoint distances agree.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
open UniversalStereo HexagonCage Set

variable {I : Type}
abbrev XYZ (I : Type) := UniversalStereo.Coord I
def distances (atoms : List I) : List (Expr (XYZ I)) :=
  (atoms.product atoms).map fun ij => pairSquare ij.1 ij.2

theorem distances_iff (atoms : List I) (full : ∀ i, i ∈ atoms) (x y : XYZ I → ℝ) :
    readings (distances atoms) x = readings (distances atoms) y ↔
      ∀ i j, ‖decode x i - decode x j‖^2 = ‖decode y i - decode y j‖^2 := by
  simp [readings,distances,List.map_inj_left,List.map_map,Function.comp_def,
    Prod.forall,full]

theorem proper_constancy (atoms : List I) (full : ∀ i, i ∈ atoms)
    (f : Formula (XYZ I)) (x : XYZ I → ℝ) :
    (∀ y, JoinedIn (domain f) x y → readings (distances atoms) x = readings (distances atoms) y) ↔
    ∀ y, JoinedIn (domain f) x y → Proper (decode x) (decode y) := by
  constructor
  · intro h y path
    have d := fun z hz => (distances_iff atoms full x z).mp (h z hz)
    rcases isEmpty_or_nonempty I with empty | someI
    · exact ⟨LinearIsometryEquiv.refl ℝ _,0,fun _ _ _ => rfl,fun i => isEmptyElim i⟩
    obtain ⟨a⟩ := someI
    refine (sameShape_iff a _ _).mp ⟨d y path,?_⟩
    intro i j k
    have c := Energy.continuous_eval (anchoredVolume a i j k)
    have sq : ∀ z ∈ pathComponentIn (domain f) x,
        (anchoredVolume a i j k).eval x ^ 2 = (anchoredVolume a i j k).eval z ^ 2 := by
      intro z hz
      simp only [eval_anchoredVolume,pow_two]
      exact Atlas.volume_product (d z hz) a i j k a i j k
    have conn := (isPathConnected_pathComponentIn path.source_mem).isConnected.isPreconnected
    simpa only [eval_anchoredVolume] using
      constant_square conn (mem_pathComponentIn_self path.source_mem) path c.continuousOn sq
  intro h y path
  refine (distances_iff atoms full x y).mpr ?_
  intro i j
  exact ((sameShape_iff i _ _).mpr (h y path)).1 i j

def flex [DecidableEq I] (atoms : List I) (f : Formula (XYZ I)) (r : Record (XYZ I)) :=
  alternative (coordinates atoms) f r (distances atoms)

variable [DecidableEq I] [Fintype I] {atoms : List I} {f : Formula (XYZ I)}
  {r s : Record (XYZ I)} {x : XYZ I → ℝ} (full : ∀ i, i ∈ atoms)
  (tags : r.map Prod.fst = coordinates atoms) (hx : States r x) (hf : f.Holds x)
include full tags hx hf

theorem flex_none :
    flex atoms f r = none ↔ ∀ y, JoinedIn (domain f) x y → Proper (decode x) (decode y) :=
  (alternative_none (covers_coordinates atoms full) tags hx hf _).trans
    (proper_constancy atoms full f x)

theorem flex_some (h : flex atoms f r = some s) :
    verify (coordinates atoms) f s = true ∧
      ∃ y, States s y ∧ JoinedIn (domain f) x y ∧
        ∃ i j, ‖decode x i - decode x j‖^2 ≠ ‖decode y i - decode y j‖^2 ∧
          ∀ t ∈ uIcc (‖decode x i - decode x j‖^2) (‖decode y i - decode y j‖^2),
            ∃ z, JoinedIn (domain f) x z ∧ ‖decode z i - decode z j‖^2 = t := by
  obtain ⟨v,y,hy,path,e,he,diff,sweep'⟩ :=
    alternative_some (covers_coordinates atoms full) tags hx hf (distances atoms) h
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp he
  refine ⟨v,y,hy,path,i,j,?_⟩
  simpa only [eval_pairSquare] using And.intro diff sweep'

assert_kernel_only distances_iff
assert_kernel_only proper_constancy
assert_kernel_only flex_none
assert_kernel_only flex_some
end TetraStereo.Combinatorics.Universal.Choice
