import TetraStereo.Combinatorics.UniversalChoiceDistances
import TetraStereo.Combinatorics.UniversalChoiceStereo
import TetraStereo.Combinatorics.UniversalFlipLiftRotate
import TetraStereo.Combinatorics.UniversalPlaneGeometryBasis

/-! # Proper rigid motions cannot produce multiple census records

The labelled mixed compiler is invariant under proper motions. Every
such orbit lies in one path component, because the rotation can be
joined to the identity through determinant-preserving isometries.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
open UniversalStereo HexagonStrip HexagonCage Set
open scoped unitInterval

theorem rotate_direct {R : I → Shape.Motion} (e : R 0 = 1)
    (hc : ∀ v : I → V, Continuous v → Continuous (fun t => R t (v t)))
    (t : I) : Shape.Direct (R t) := by
  intro u v w
  let g := fun s => det (R s u) (R s v) (R s w)
  have cont : Continuous g := by
    have cu := hc (fun _ => u) continuous_const
    have cv := hc (fun _ => v) continuous_const
    have cw := hc (fun _ => w) continuous_const
    unfold g det
    fun_prop
  have zero : g 0 = det u v w := by simp [g,e]
  have sq (s : I) (_ : s ∈ (univ : Set I)) : g 0 ^ 2 = g s ^ 2 := by
    rw [zero]
    simp only [g,pow_two,HexagonOrbit.mixed_gram,LinearIsometryEquiv.inner_map_map]
  exact (constant_square isPreconnected_univ (mem_univ _) (mem_univ t)
    cont.continuousOn sq).symm.trans zero

variable {ι : Type} [DecidableEq ι] {atoms : List ι} {cs : List (Constraint ι)}
  {x y : XYZ ι → ℝ} (full : ∀ i, i ∈ atoms)

include full in
theorem proper_joined (hx : (compile atoms cs).Holds x) (m : Proper (decode x) (decode y)) :
    JoinedIn (domain (compile atoms cs)) x y := by
  obtain ⟨A,b,ha,match'⟩ := m
  obtain ⟨R,r0,r1,hc⟩ := Shape.rotationPath A ha
  let move := fun (t : I) i => R t (decode x i) + (t : ℝ) • b
  have c : Continuous (fun t => encode (move t)) := by
    refine continuous_pi ?_
    rintro ⟨i,j⟩
    have h : Continuous (fun t => move t i) :=
      (hc (fun _ => decode x i) continuous_const).add (by fun_prop)
    exact (PiLp.continuous_apply 2 _ j).comp h
  have h0 : encode (move 0) = x := by
    funext i
    simp [encode,move,r0]
    rfl
  have h1 : encode (move 1) = y := by
    funext i
    simp [encode,move,r1,match']
    rfl
  refine ⟨⟨⟨_,c⟩,h0,h1⟩,fun t => ?_⟩
  change (compile atoms cs).Holds (encode (move t))
  rw [compile_iff _ _ _ full,decode_encode]
  have h : Proper (decode x) (move t) := ⟨R t,(t : ℝ) • b,rotate_direct r0 hc t,fun _ => rfl⟩
  exact (Plane.proper_realizes h cs).mp ((compile_iff _ _ _ full).mp hx)


def families (atoms : List ι) (cs : List (Constraint ι)) :=
  census (coordinates atoms) (compile atoms cs)

def rigid (atoms : List ι) (cs : List (Constraint ι)) :=
  (families atoms cs).filter fun r => (flex atoms (compile atoms cs) r).isNone

variable [Fintype ι] {r s : Record (XYZ ι)}
include full

theorem families_count (cs : List (Constraint ι)) :
    (families atoms cs).length = Nat.card (ZerothHomotopy {x | Realizes cs (decode x)}) := by
  have e : {x | Realizes cs (decode x)} = domain (compile atoms cs) :=
    Set.ext fun x => (compile_iff _ _ x full).symm
  rw [e]
  exact census_count (covers_coordinates atoms full) _

theorem distinct_families (hr : r ∈ families atoms cs) (hs : s ∈ families atoms cs)
    (hx : States r x) (hy : States s y) (h : Proper (decode x) (decode y)) : r = s := by
  have cov := covers_coordinates atoms full
  have a := census_sound cov hr
  have b := census_sound cov hs
  have fx := (verified cov a).2 x hx
  have fy := (verified cov b).2 y hy
  have br := (block_iff cov ((verify_iff cov _ _).mp a).1 hx fx y).mpr (proper_joined full fx h)
  have bs := (block_iff cov ((verify_iff cov _ _).mp b).1 hy fy y).mpr (JoinedIn.refl fy)
  exact ((census_partition cov _ _).mp fy).unique ⟨hr,br⟩ ⟨hs,bs⟩

theorem rigid_orbit (hr : r ∈ rigid atoms cs) (hx : States r x) (y : XYZ ι → ℝ) :
    JoinedIn (domain (compile atoms cs)) x y ↔ Proper (decode x) (decode y) := by
  obtain ⟨mem,none⟩ := List.mem_filter.mp hr
  have cov := covers_coordinates atoms full
  have a := census_sound cov mem
  have fx := (verified cov a).2 x hx
  exact ⟨(flex_none full ((verify_iff cov _ _).mp a).1 hx fx).mp
    (Option.isNone_iff_eq_none.mp none) y,proper_joined full fx⟩

assert_kernel_only rotate_direct
assert_kernel_only proper_joined
assert_kernel_only families_count
assert_kernel_only distinct_families
assert_kernel_only rigid_orbit
end TetraStereo.Combinatorics.Universal.Choice
