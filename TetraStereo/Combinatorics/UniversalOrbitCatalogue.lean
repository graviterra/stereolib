import TetraStereo.Combinatorics.UniversalOrbitRecords
import TetraStereo.Combinatorics.UniversalOrbitGeometryPairs

/-! # Exact shape counts with marked atom exchanges

Both policies count the image of the feasible set inside a quotient of
all placements. No invariance of the input constraints under the graph
automorphisms is needed. In the finite case one checked algebraic record
survives for every class. In the infinite case there are continuum many.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit
open Cell
variable {α β : Type}

open UniversalStereo Cardinal Set

variable {I : Type} [DecidableEq I] {atoms : List I} {f : Formula (XYZ I)}
  (m : Marking I) (reflect : Bool)

def representatives (atoms : List I) (f : Formula (XYZ I)) :=
  trim (pairTest (coordinates atoms) (compareF atoms m reflect)) (census (coordinates atoms) f)

def fixed (atoms : List I) (f : Formula (XYZ I)) :=
  (census (coordinates atoms) f).all fun r => (flex atoms f r).isNone

def count (atoms : List I) (f : Formula (XYZ I)) : Option ℕ :=
  if fixed atoms f then some (representatives m reflect atoms f).length else none

theorem fixed_iff (atoms : List I) (f : Formula (XYZ I)) :
    fixed atoms f = true ↔ ∀ r ∈ census (coordinates atoms) f, flex atoms f r = none := by
  simp [fixed,List.all_eq_true]

variable (full : ∀ i, i ∈ atoms)
include full

theorem representatives_sound {r} (hr : r ∈ representatives m reflect atoms f) :
    verify (coordinates atoms) f r = true :=
  census_sound (covers_coordinates atoms full) (trim_sub _ _ hr)

theorem representatives_exact (f : Formula (XYZ I)) :
    let code := orbit m reflect ∘ point
    ((representatives m reflect atoms f).map code).Nodup ∧
    ∀ b, b ∈ (representatives m reflect atoms f).map code ↔
      b ∈ (census (coordinates atoms) f).map code := by
  apply trim_exact
  intro r hr s hs
  have cov := covers_coordinates atoms full
  rw [pairTest_iff cov _ (census_sound cov hr) (census_sound cov hs),compareF_iff full]
  rfl

variable [Fintype I]

theorem representatives_cover (finite : fixed atoms f = true) :
    {b | b ∈ (representatives m reflect atoms f).map (orbit m reflect ∘ point)} =
      orbit m reflect '' domain f := by
  have cov := covers_coordinates atoms full
  ext b
  rw [mem_setOf,(representatives_exact m reflect full f).2,List.mem_map]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨point r,(point_spec cov (census_sound cov hr)).2,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨r,hr,hb⟩ := census_covers cov (f := f) hy
  have ok := census_sound cov hr
  have tags := ((verify_iff cov _ _).mp ok).1
  obtain ⟨hx,hf⟩ := point_spec cov ok
  have path := (block_iff cov tags hx hf y).mp hb
  have fixed' := (fixed_iff _ _).mp finite
  exact ⟨r,hr,proper_orbit ((flex_none full tags hx hf).mp (fixed' r hr) y path)⟩

theorem representatives_count (finite : fixed atoms f = true) :
    #(orbit m reflect '' domain f) =
      ((representatives m reflect atoms f).length : Cardinal) := by
  classical
  let rs := (representatives m reflect atoms f).map (orbit m reflect ∘ point)
  have eq : orbit m reflect '' domain f = (rs.toFinset : Set _) := by
    rw [← representatives_cover m reflect full finite]
    ext
    exact List.mem_toFinset.symm
  rw [eq,Finset.coe_sort_coe,Cardinal.mk_coe_finset,List.toFinset_card_of_nodup
    (representatives_exact m reflect full f).1,List.length_map]

theorem count_spec (f : Formula (XYZ I)) :
    #(orbit m reflect '' domain f) = match count m reflect atoms f with
      | some n => (n : Cardinal)
      | none => 𝔠 := by
  by_cases moving : fixed atoms f = true
  · rw [count,if_pos moving]
    exact representatives_count m reflect full moving
  rw [count,if_neg moving]
  rw [fixed_iff] at moving
  push Not at moving
  obtain ⟨r,hr,e⟩ := moving
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp e
  have cov := covers_coordinates atoms full
  obtain ⟨tags,x,hx,hf⟩ := (verify_iff cov _ _).mp (census_sound cov hr)
  obtain ⟨_,y,_,_,i,j,ne,sweep'⟩ := flex_some full tags hx hf hs
  apply le_antisymm (coordinate_bound _ _)
  apply sweep_lower squareAt _ (fun _ _ _ _ eq => orbit_support eq) ne
  intro t ht
  obtain ⟨z,path,eq⟩ := sweep' t ht
  exact ⟨z,path.target_mem,(i,j),eq⟩

assert_kernel_only fixed_iff
assert_kernel_only representatives_sound
assert_kernel_only representatives_exact
assert_kernel_only representatives_cover
assert_kernel_only representatives_count
assert_kernel_only count_spec
end TetraStereo.Combinatorics.Universal.Choice.Orbit
