import TetraStereo.Combinatorics.UniversalOrbitTensorPickFormula
import TetraStereo.Combinatorics.UniversalOrbitTensorSelector

/-!
# Exact minimal messages across a rational semialgebraic cut

For a permitted left input x the message must remember exactly which
right inputs y make R(x,y) true. The prefix filter f is explicit. With
top it counts a possible dead state. Restricting f to extendable inputs
discards that state. Neither side needs to be finite or bounded.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Energy.Scale
variable {α β B : Type}

open Cardinal

variable [DecidableEq α] [DecidableEq β] (xs : List α) (ys : List β)
  (R : Formula (α ⊕ β)) (f : Formula α)

def step (E : Formula (α ⊕ α)) (i : α) (g : Formula α) :=
  g.and (pickF i (fibre xs i E g) (.var i))

def leaders := chooseAll (step xs (equivalent xs ys R)) xs f
def messages := size xs (leaders xs ys R f)
def records := census xs (leaders xs ys R f)

variable {xs ys} (full : ∀ i, i ∈ xs) (right : ∀ j, j ∈ ys)
include full

theorem step_spec {E : Formula (α ⊕ α)} {code : (α → ℝ) → B} (h : Compares E code) :
    Reducer code (step xs E) := by
  intro i g x
  have e : {t | (fibre xs i E g).Holds (Sum.elim (fun _ => t) x)} =
      optionsAt code i g (code x) := Set.ext (fibre_iff full i h g x)
  rw [step,Formula.Holds,pickF_iff,e]
  rfl

include right

theorem leads :
    ∀ x, f.Holds x → ∃! z, (leaders xs ys R f).Holds z ∧ future R z = future R x := by
  intro x hx
  have h : Compares (equivalent xs ys R) (future R) := equivalent_iff full right R
  have ok := step_spec full h
  obtain ⟨z,hz,a⟩ := keeps ok full h xs f x hx
  exact ⟨z,⟨hz,a⟩,fun u hu => funext fun i =>
    agree ok xs f u z hu.1 hz (hu.2.trans a.symm) i (full i)⟩

theorem leader_sound {z} (hz : (leaders xs ys R f).Holds z) : f.Holds z :=
  subset (step_spec full (equivalent_iff full right R)) xs f hz

variable [Fintype α]
theorem messages_spec : #(future R '' domain f) =
    match messages xs ys R f with
    | some n => (n : Cardinal)
    | none => 𝔠 :=
  count_image (step_spec full (equivalent_iff full right R)) full (equivalent_iff full right R) f

theorem record_for {n} (finite : messages xs ys R f = some n)
    (x : α → ℝ) (hx : f.Holds x) :
    ∃! r, r ∈ records xs ys R f ∧ ∃ z, States r z ∧ future R z = future R x := by
  obtain ⟨z,hz,h⟩ := leads R f full right x hx
  obtain ⟨r,hr,hrz⟩ := (finite_partition full finite z).mp hz.1
  refine ⟨r,⟨hr.1,z,hr.2,hz.2⟩,?_⟩
  rintro s ⟨hs,y,hy,e⟩
  have a : (leaders xs ys R f).Holds y := (verified full (census_sound full hs)).2 y hy
  have eq := h y ⟨a,e⟩
  subst y
  exact hrz s ⟨hs,hy⟩

theorem message_minimum {T : Type} (send : (α → ℝ) → T) (read : T → (β → ℝ) → Prop)
    (exact' : ∀ x, f.Holds x → ∀ y, read (send x) y ↔ R.Holds (Sum.elim x y)) :
    (match messages xs ys R f with
      | some n => (n : Cardinal)
      | none => 𝔠) ≤ #(send '' domain f) := by
  rw [← messages_spec R f full right]
  apply image_bound
  intro x hx z hz eq
  ext y
  simp only [future,mem_setOf,← exact' x hx,← exact' z hz,eq]

assert_kernel_only step_spec
assert_kernel_only leads
assert_kernel_only leader_sound
assert_kernel_only messages_spec
assert_kernel_only record_for
assert_kernel_only message_minimum
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
