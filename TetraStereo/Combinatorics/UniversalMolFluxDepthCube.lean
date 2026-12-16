import TetraStereo.Combinatorics.UniversalMolFluxDepth
import Mathlib.Data.Fintype.Powerset

/-!
# Folding independent steps to a fixed binary cube of depths

A translation by one step has a canonical effect on parity. Choose one
origin in each coset of the integer span. The integral coordinates relative
to that origin are unique. Reducing them modulo two preserves every
prescribed unsigned increment, even for a dense subgroup of the line.
The choice of origins need not be computable or continuous.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

variable {K : Type} [Fintype K] (d : K → ℝ)
noncomputable section

private def valZ (z : K → ℤ) := ∑ k, z k • d k

private theorem valZ_add (z w : K → ℤ) : valZ d (z+w) = valZ d z + valZ d w := by
  simp [valZ,add_smul,Finset.sum_add_distrib]

private theorem valZ_sub (z w : K → ℤ) : valZ d (z-w) = valZ d z - valZ d w := by
  simp [valZ,sub_smul,Finset.sum_sub_distrib]

private def fiber (x : ℝ) : Set ℝ := {y | ∃ z, y + valZ d z = x}

private theorem fiber_nonempty (x : ℝ) : (fiber d x).Nonempty :=
  ⟨x,0,by simp [valZ]⟩

private def origin (x : ℝ) : ℝ := (fiber_nonempty d x).choose

private theorem origin_spec (x : ℝ) : ∃ z, origin d x + valZ d z = x :=
  (fiber_nonempty d x).choose_spec

private def coord (x : ℝ) : K → ℤ := (origin_spec d x).choose

private theorem coord_spec (x : ℝ) : origin d x + valZ d (coord d x) = x :=
  (origin_spec d x).choose_spec

private theorem origin_shift (x : ℝ) (w : K → ℤ) :
    origin d (x + valZ d w) = origin d x := by
  have same : fiber d (x + valZ d w) = fiber d x := by
    ext y
    constructor
    · rintro ⟨z,h⟩
      exact ⟨z-w,by rw [valZ_sub,← add_sub_assoc,h,add_sub_cancel_right]⟩
    rintro ⟨z,h⟩
    exact ⟨z+w,by rw [valZ_add,← add_assoc,h]⟩
  exact congrArg (fun s : {t : Set ℝ // t.Nonempty} => s.property.choose)
    (Subtype.ext same : (⟨_,fiber_nonempty d (x+valZ d w)⟩ : {t : Set ℝ // t.Nonempty}) =
      ⟨_,fiber_nonempty d x⟩)

private theorem coord_shift (h : LinearIndependent ℤ d) (x : ℝ) (w : K → ℤ) :
    coord d (x + valZ d w) = coord d x + w := by
  apply funext
  apply Fintype.linearIndependent_iffₛ.mp h
  apply add_left_cancel (a := origin d x)
  change origin d x + valZ d (coord d (x + valZ d w)) =
    origin d x + valZ d (coord d x + w)
  rw [valZ_add,← add_assoc,coord_spec,← origin_shift d x w,coord_spec]

private theorem coord_step (h : LinearIndependent ℤ d) [DecidableEq K] (x : ℝ) (k i : K) :
    coord d (x + d k) i = coord d x i + if i = k then 1 else 0 := by
  let w : K → ℤ := fun j => if j = k then 1 else 0
  have ev : valZ d w = d k := by simp [valZ,w,ite_smul]
  have step := congrFun (coord_shift d h x w) i
  rw [ev] at step
  exact step

/-- Every subset defines a possible folded depth. -/
def cube : Finset ℝ :=
  (Finset.univ : Finset (Finset K)).image (fun t => ∑ i ∈ t, d i)

theorem mem_cube (t : Finset K) : ∑ i ∈ t, d i ∈ cube d :=
  Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩

private def oddSet (x : ℝ) : Finset K :=
  Finset.univ.filter (fun k => coord d x k % 2 = 1)

def foldDepth (x : ℝ) := ∑ i ∈ oddSet d x, d i

theorem foldDepth_mem (x : ℝ) : foldDepth d x ∈ cube d := mem_cube d _

theorem foldDepth_step (h : LinearIndependent ℤ d) (x : ℝ) (k : K) :
    foldDepth d (x+d k) - foldDepth d x = d k ∨
    foldDepth d (x+d k) - foldDepth d x = -d k := by
  classical
  have own : k ∈ oddSet d (x+d k) ↔ k ∉ oddSet d x := by
    simp [oddSet,coord_step d h]
    omega
  have other (i : K) (ne : i ≠ k) : i ∈ oddSet d (x+d k) ↔ i ∈ oddSet d x := by
    simp [oddSet,coord_step d h,ne]
  by_cases active : k ∈ oddSet d x
  · right
    have flip : oddSet d x = insert k (oddSet d (x+d k)) := by
      ext i
      by_cases ne : i = k
      · simp [ne,active]
      simp [ne,other i ne]
    have fresh : k ∉ oddSet d (x+d k) := by simp [own,active]
    rw [foldDepth,foldDepth,flip,Finset.sum_insert fresh]
    ring
  left
  have flip : oddSet d (x+d k) = insert k (oddSet d x) := by
    ext i
    by_cases ne : i = k
    · simp [ne,own,active]
    simp [ne,other i ne]
  rw [foldDepth,foldDepth,flip,Finset.sum_insert active,add_sub_cancel_right]

theorem cube_palette (h : LinearIndependent ℤ d) : Palette d (cube d) :=
  fun _ => ⟨foldDepth d,fun x k _ _ => foldDepth_step d h x k,fun x _ => foldDepth_mem d x⟩

/-- A retained step toggles precisely one coordinate, whichever of the
two directions the new placement chooses. -/
private theorem kept_parity (h : LinearIndependent ℤ d) [DecidableEq K]
    {x y : ℝ} (k i : K) (step : y - x = d k ∨ y - x = -d k) :
    coord d y i % 2 = (coord d x i + if i = k then 1 else 0) % 2 := by
  rcases step with e|e
  · rw [show y = x+d k by linarith,coord_step d h]
  have t := coord_step d h y k i
  rw [show y+d k = x by linarith] at t
  rw [t]
  split <;> omega

private theorem cube_parity (h : LinearIndependent ℤ d) [DecidableEq K]
    {f : ℝ → ℝ} (hf : Keeps d (cube d) f) (t : Finset K) (i : K) :
    coord d (f (∑ j ∈ t, d j)) i % 2 =
      (coord d (f 0) i + if i ∈ t then 1 else 0) % 2 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert k t fresh ih =>
    have add : ∑ j ∈ insert k t, d j = (∑ j ∈ t, d j) + d k := by
      rw [Finset.sum_insert fresh,add_comm]
    have step := hf _ k (mem_cube d t) (add ▸ mem_cube d (insert k t))
    rw [add,kept_parity d h k i step]
    by_cases eq : i = k
    · subst i
      simp [fresh] at ih ⊢
      omega
    simp [eq,ih]

theorem cube_injective (h : LinearIndependent ℤ d)
    {f : ℝ → ℝ} (hf : Keeps d (cube d) f) :
    Function.Injective (fun t : Finset K => f (∑ j ∈ t, d j)) := by
  classical
  intro t u eq
  ext i
  have a := cube_parity d h hf t i
  have b := cube_parity d h hf u i
  change f (∑ j ∈ t, d j) = f (∑ j ∈ u, d j) at eq
  rw [eq] at a
  by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;> simp [ht,hu] at a b ⊢ <;> omega

theorem cube_image_card (h : LinearIndependent ℤ d)
    {f : ℝ → ℝ} (hf : Keeps d (cube d) f) :
    ((cube d).image f).card = 2 ^ Fintype.card K := by
  rw [cube,Finset.image_image, Function.comp_def,Finset.card_image_of_injective _ (cube_injective d h hf),
    Finset.card_univ,Fintype.card_finset]

theorem cube_card (h : LinearIndependent ℤ d) : (cube d).card = 2 ^ Fintype.card K := by
  have identity : Keeps d (cube d) id := fun _ _ _ _ => Or.inl (by simp)
  simpa using cube_image_card d h identity

theorem independent_palette (h : LinearIndependent ℤ d) :
    ∃ P : Finset ℝ, Palette d P ∧ P.card = 2 ^ Fintype.card K :=
  ⟨cube d,cube_palette d h,cube_card d h⟩

theorem independent_levels_iff (h : LinearIndependent ℤ d) (n : ℕ) :
    BoundedLevels d n ↔ 2 ^ Fintype.card K ≤ n := by
  constructor
  · intro hn
    obtain ⟨f,hf,b⟩ := hn (cube d)
    rwa [cube_image_card d h hf] at b
  intro budget S
  obtain ⟨f,hf,b⟩ := (cube_palette d h).bounded d S
  rw [cube_card d h] at b
  exact ⟨f,hf,b.trans budget⟩

assert_kernel_only mem_cube
assert_kernel_only foldDepth_mem
assert_kernel_only foldDepth_step
assert_kernel_only cube_palette
assert_kernel_only cube_injective
assert_kernel_only cube_image_card
assert_kernel_only cube_card
assert_kernel_only independent_palette
assert_kernel_only independent_levels_iff

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth
