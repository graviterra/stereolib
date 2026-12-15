import TetraStereo.Combinatorics.UniversalCellLift
import TetraStereo.Combinatorics.UniversalEnergyComponentCountFibre

/-!
# One spatial coordinate, with arbitrary real parameters held fixed

Move coordinate i to the distinguished vertical name. The other
coordinates keep their original labels. No enumeration of parameter
names is required.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Set Energy.ComponentCount

variable {α β : Type} [DecidableEq α] (i : α)

abbrev Other := {j : α // j ≠ i}

def remaining (xs : List α) : List (Other i) :=
  xs.filterMap fun j => if h : j = i then none else some ⟨j,h⟩

theorem remaining_full {xs : List α} (h : ∀ j, j ∈ i::xs) (j : Other i) :
    j ∈ remaining i xs := by
  obtain ⟨j,hj⟩ := j
  exact List.mem_filterMap.mpr ⟨j,(List.mem_cons.mp (h j)).resolve_left hj,by simp [hj]⟩

def front : α ⊕ β → Option (Other i ⊕ β)
  | .inl j => if h : j = i then none else some (.inl ⟨j,h⟩)
  | .inr u => some (.inr u)

def back : Option (Other i ⊕ β) → α ⊕ β
  | none => .inl i
  | some (.inl j) => .inl j.val
  | some (.inr u) => .inr u

@[simp] theorem front_back (j : Option (Other i ⊕ β)) : front i (back i j) = j := by
  rcases j with _ | (⟨j,h⟩ | u)
  · simp [front,back]
  · simp [front,back,h]
  rfl

@[simp] theorem back_front (j : α ⊕ β) : back i (front i j) = j := by
  cases j with
  | inl j => by_cases h : j = i <;> simp [front,back,h]
  | inr u => rfl

variable (f : Formula (α ⊕ β)) (w : List ℤ) (g : Formula (Other i ⊕ β)) (b : β → ℝ)

def raised : Formula (α ⊕ β) :=
  ((g.rename some).and (profile (tower (f.rename (front i))) w)).rename (back i)

theorem raised_iff (x : α → ℝ) :
    x ∈ fibre (raised i f w g) b ↔
      (fun j : Other i => x j.val) ∈ fibre g b ∧
      signs (tower (f.rename (front i))) (Sum.elim x b ∘ back i) = w := by
  have h : (Sum.elim x b ∘ back i) ∘ some =
      Sum.elim (fun j : Other i => x j.val) b := by funext j; cases j <;> rfl
  simp only [fibre,mem_setOf_eq,raised,Formula.holds_rename,Formula.Holds,profile_iff,h]

def cylinder (C : Set (Other i → ℝ)) : Set (Other i ⊕ β → ℝ) :=
  (fun x => Sum.elim x b) '' C

theorem raised_connected (hc : IsPreconnected (fibre g b)) [DecidableEq β] (r : β)
    (ok : fibre g b ⊆ fibre (foot (.inr r) (f.rename (front i)) w) b) :
    IsPreconnected (fibre (raised i f w g) b) := by
  have base : IsPreconnected (cylinder i b (fibre g b)) := by
    apply hc.image
    apply Continuous.continuousOn
    apply continuous_pi
    rintro (j|u)
    · exact continuous_apply j
    exact continuous_const
  have hp := lift_connected (f.rename (front i)) _ w (by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,_,ht⟩ := (foot_iff _ _ _ _).mp (ok hx)
    exact ⟨t,ht⟩) base
  let read := fun (z : Option (Other i ⊕ β) → ℝ) (j : α) => z (front i (.inl j))
  have hr : Continuous read := continuous_pi fun j => continuous_apply (front i (.inl j))
  convert hp.image read hr.continuousOn using 1
  ext x
  rw [raised_iff]
  constructor
  · rintro ⟨hx,hw⟩
    refine ⟨Sum.elim x b ∘ back i,⟨⟨_,hx,?_⟩,hw⟩,?_⟩
    · funext j; cases j <;> rfl
    funext j
    simp [read]
  rintro ⟨z,⟨⟨y,hy,he⟩,hw⟩,rfl⟩
  have h : Sum.elim (read z) b = z ∘ front i := by
    funext j
    cases j with
    | inl j => rfl
    | inr u => exact congrFun he (.inr u)
  have hol : (fun j : Other i => read z j.val) = y := by
    funext j
    change z (front i (back i (some (.inl j)))) = _
    rw [front_back]
    exact (congrFun he (.inl j)).symm
  have ret : Sum.elim (read z) b ∘ back i = z := by
    rw [h]
    funext j
    simp
  exact ⟨hol.symm ▸ hy,by rwa [ret]⟩

assert_kernel_only remaining_full
assert_kernel_only raised_iff
assert_kernel_only raised_connected
end TetraStereo.Combinatorics.Universal.Cell
