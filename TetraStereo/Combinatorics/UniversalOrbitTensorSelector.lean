import TetraStereo.Combinatorics.UniversalOrbitTensorPick
import TetraStereo.Combinatorics.UniversalOrbitTensorProjection
import TetraStereo.Combinatorics.UniversalOrbitTensorSize

/-!
# One point per class with no boundedness or closedness requirements

Choose one coordinate at a time from each current class. Projection
retains the whole fibre, and the choice depends only on the set of
possible values. This prevents different members of the same class
from making different choices. The class map can take values in any
type, including a set of real continuations.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Energy.Scale
variable {α β B : Type}

open Cardinal

variable {xs : List α} {E : Formula (α ⊕ α)} {code : (α → ℝ) → B}

def Reducer (code : (α → ℝ) → B) (step : α → Formula α → Formula α) : Prop :=
  ∀ i f x, (step i f).Holds x ↔ f.Holds x ∧ Pick (optionsAt code i f (code x)) (x i)

def chooseAll (step : α → Formula α → Formula α) : List α → Formula α → Formula α
  | [],f => f
  | i :: is,f => chooseAll step is (step i f)

theorem pick_options [DecidableEq α] (full : ∀ i, i ∈ xs) (h : Compares E code)
    (i : α) (f : Formula α) (x : α → ℝ) (hx : f.Holds x) :
    ∃! t, Pick (optionsAt code i f (code x)) t := by
  refine pick_finite ?_ ⟨x i,x,hx,rfl,rfl⟩
  let r := Sum.elim (fun _ : Unit => (0 : ℝ)) x
  have eq : optionsAt code i f (code x) =
      {t | (fibre xs i E f).Holds (Function.update r (Sum.inl ()) t)} := by
    ext t
    have put : Function.update r (Sum.inl ()) t = Sum.elim (fun _ => t) x := by
      funext k
      rcases k with u|j
      · cases u; simp
      simp [r]
    rw [mem_setOf,put,fibre_iff full i h]
  rw [eq]
  exact fibre_frontier _ _ _

variable {step : α → Formula α → Formula α} (ok : Reducer code step)
include ok

theorem subset (is : List α) (f : Formula α) :
    domain (chooseAll step is f) ⊆ domain f := by
  induction is generalizing f with
  | nil => exact Subset.rfl
  | cons i is ih =>
    exact fun x hx => ((ok i f x).mp (ih (step i f) hx)).1

theorem agree (is : List α) (f : Formula α) (x y : α → ℝ)
    (hx : (chooseAll step is f).Holds x) (hy : (chooseAll step is f).Holds y)
    (eq : code x = code y) : ∀ i ∈ is, x i = y i := by
  induction is generalizing f with
  | nil => simp
  | cons i is ih =>
    have a := ((ok i f x).mp (subset ok is (step i f) hx)).2
    have b := ((ok i f y).mp (subset ok is (step i f) hy)).2
    rw [eq] at a
    exact List.forall_mem_cons.mpr ⟨pick_unique a b,ih _ hx hy⟩

variable [DecidableEq α] (full : ∀ i, i ∈ xs) (h : Compares E code)
include full h

theorem keeps (is : List α) (f : Formula α) (x : α → ℝ) (hx : f.Holds x) :
    ∃ y, (chooseAll step is f).Holds y ∧ code y = code x := by
  induction is generalizing f x with
  | nil => exact ⟨x,hx,rfl⟩
  | cons i is ih =>
    obtain ⟨t,p,_⟩ := pick_options full h i f x hx
    obtain ⟨z,hz,e,a⟩ := pick_mem p
    have keep : (step i f).Holds z := (ok i f z).mpr ⟨hz,by rwa [e,a]⟩
    obtain ⟨y,hy,ey⟩ := ih _ _ keep
    exact ⟨y,hy,ey.trans e⟩

theorem count_image [Fintype α] (f : Formula α) :
    #(code '' domain f) = match size xs (chooseAll step xs f) with
      | some n => (n : Cardinal)
      | none => 𝔠 := by
  let G := chooseAll step xs f
  let q : domain G → code '' domain f :=
    fun x => ⟨_,x.val,subset ok xs f x.property,rfl⟩
  have bij : Function.Bijective q := by
    constructor
    · intro x y eq
      have e : code x.val = code y.val := congrArg Subtype.val eq
      exact Subtype.ext (funext fun i => agree ok xs f _ _ x.property y.property e i (full i))
    rintro ⟨_,x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := keeps ok full h xs f x hx
    exact ⟨⟨y,hy⟩,Subtype.ext eq⟩
  exact (Cardinal.mk_congr (Equiv.ofBijective q bij)).symm.trans (size_spec full G)

assert_kernel_only pick_options
assert_kernel_only subset
assert_kernel_only agree
assert_kernel_only keeps
assert_kernel_only count_image
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
