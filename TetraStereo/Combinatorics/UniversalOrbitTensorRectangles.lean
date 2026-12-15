import TetraStereo.Combinatorics.UniversalOrbitTensorMessages

/-!
# Exact disjoint decomposition into a finite table of continuation tests

A finite answer yields an actual list of pairs of rational polynomial
formulas, one pair for each attainable continuation set. The left tests
partition all admitted inputs. A pair with an empty right test denotes
a dead state. An infinite answer precludes even a finite cover by
overlapping rectangles with arbitrary, possibly nondefinable sides.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Energy.Scale
variable {α β B : Type}

open Cardinal
variable [DecidableEq α] [DecidableEq β] (xs : List α) (ys : List β)
  (R : Formula (α ⊕ β)) (f : Formula α)

def names : List (α ⊕ β) := xs.map Sum.inl ++ ys.map Sum.inr

def projectLeft : Formula β :=
  match ys with
  | [] => if decideSat (names xs ([] : List β)) R then .top else .bot
  | j :: _ => someF xs j R

def pinLeft (r : Record α) (g : Formula (α ⊕ β)) :=
  ((bindings r).rename Sum.inl).and g

def send (r : Record α) := f.and (projectLeft xs xs (pinLeft r (equivalent xs ys R)))
def read (r : Record α) := projectLeft xs ys (pinLeft r R)

def rectangles :=
  (records xs ys R f).map fun r => (send xs ys R f r,read xs ys R r)

variable {xs ys} (full : ∀ i, i ∈ xs) (right : ∀ j, j ∈ ys)
include full right

theorem projectLeft_iff (y : β → ℝ) :
    (projectLeft xs ys R).Holds y ↔ ∃ x, R.Holds (Sum.elim x y) := by
  cases ys with
  | cons j _ => exact someF_iff _ full j R y
  | nil =>
    have all' : ∀ i, i ∈ names xs ([] : List β) := by
      rintro (i|i)
      · simp [names,full]
      exact (List.not_mem_nil (right i)).elim
    have e : R.Sat ↔ ∃ x, R.Holds (Sum.elim x y) := by
      constructor
      · rintro ⟨z,h⟩
        have h' : z = Sum.elim (z ∘ Sum.inl) y := by
          funext i
          rcases i with i|i
          · rfl
          exact (List.not_mem_nil (right i)).elim
        exact ⟨_,h' ▸ h⟩
      exact fun ⟨_,h⟩ => ⟨_,h⟩
    rw [← e,← decideSat_iff _ _ all',projectLeft]
    split
    · exact iff_of_true trivial ‹_›
    exact iff_of_false id ‹_›

theorem send_iff (r : Record α) (x : α → ℝ) :
    (send xs ys R f r).Holds x ↔
      f.Holds x ∧ ∃ z, States r z ∧ future R z = future R x := by
  simp only [send,Formula.Holds,projectLeft_iff _ full full,pinLeft,Formula.holds_rename,
    bindings_iff,equivalent_iff full right]
  rfl

theorem read_iff (r : Record α) (y : β → ℝ) :
    (read xs ys R r).Holds y ↔ ∃ z, States r z ∧ y ∈ future R z := by
  simp only [read,projectLeft_iff _ full right,pinLeft,Formula.Holds,Formula.holds_rename,bindings_iff]
  rfl

variable [Fintype α]

theorem partition {n} (h : messages xs ys R f = some n) (x : α → ℝ) :
    f.Holds x ↔ ∃! r, r ∈ records xs ys R f ∧ (send xs ys R f r).Holds x := by
  constructor
  · intro hx
    simpa only [send_iff R f full right,hx,true_and] using record_for R f full right h x hx
  rintro ⟨r,⟨_,a⟩,_⟩
  exact ((send_iff R f full right r x).mp a).1

omit [Fintype α] in
theorem decode_state {r} (hr : r ∈ records xs ys R f) (x : α → ℝ)
    (hx : (send xs ys R f r).Holds x) (y : β → ℝ) :
    (read xs ys R r).Holds y ↔ R.Holds (Sum.elim x y) := by
  obtain ⟨_,z,hz,e⟩ := (send_iff R f full right r x).mp hx
  rw [read_iff R full right]
  change _ ↔ y ∈ future R x
  rw [← e]
  constructor
  · rintro ⟨u,hu,h⟩
    have eq := (verified full (census_sound full hr)).1.unique hu hz
    exact eq ▸ h
  exact fun a => ⟨z,hz,a⟩

theorem rectangles_iff {n} (h : messages xs ys R f = some n) (x : α → ℝ) (y : β → ℝ) :
    (∃ p ∈ rectangles xs ys R f, p.1.Holds x ∧ p.2.Holds y) ↔
      f.Holds x ∧ R.Holds (Sum.elim x y) := by
  constructor
  · rintro ⟨_,hp,hx,hy⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact ⟨((send_iff R f full right _ x).mp hx).1,(decode_state R f full right hr x hx y).mp hy⟩
  rintro ⟨hx,hy⟩
  obtain ⟨r,⟨hr,a⟩,_⟩ := (partition R f full right h x).mp hx
  exact ⟨_,List.mem_map_of_mem (f := fun r => (send xs ys R f r,read xs ys R r)) hr,
    a,(decode_state R f full right hr x a y).mpr hy⟩

theorem no_rectangles (h : messages xs ys R f = none)
    {T : Type} [Fintype T] (A : T → Set (α → ℝ)) (B : T → Set (β → ℝ)) :
    ¬ ∀ x, f.Holds x → ∀ y, (∃ t, x ∈ A t ∧ y ∈ B t) ↔ R.Holds (Sum.elim x y) := by
  classical
  intro good
  have b := message_minimum R f full right (fun x => {t | x ∈ A t})
    (fun s y => ∃ t ∈ s, y ∈ B t) good
  rw [h] at b
  have c : 𝔠 ≤ #(Set T) := b.trans (mk_set_le _)
  exact (aleph0_lt_continuum.not_ge (c.trans mk_le_aleph0))

assert_kernel_only projectLeft_iff
assert_kernel_only send_iff
assert_kernel_only read_iff
assert_kernel_only partition
assert_kernel_only decode_state
assert_kernel_only rectangles_iff
assert_kernel_only no_rectangles
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
