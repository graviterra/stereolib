import TetraStereo.Combinatorics.UniversalChoiceSlice

/-! # Extracting one joint algebraic point by repeated extension

After each choice we conjoin the chosen root to the *current* problem.
Thus an existential extension of the next coordinate always exists.
The variable order need not be injective or nonempty.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}

abbrev Picker := Formula Unit → RootCode

def Picks (p : Picker) := ∀ f : Formula Unit, f.Sat →
  ∃ t, Represents (p f) t ∧ f.Holds (fun _ => t)

variable [DecidableEq α] {xs : List α} {p : Picker}

def collect (p : Picker) (xs : List α) : List α → Formula α → Record α
  | [], _ => []
  | i :: is, f =>
    let c := p (slice xs i f)
    (i,c) :: collect p xs is (f.and (pin i c))

theorem collect_tags (p : Picker) (xs is : List α) (f : Formula α) :
    (collect p xs is f).map Prod.fst = is := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih => simp [collect,ih]

theorem collect_sound (hp : Picks p) (full : ∀ i, i ∈ xs)
    (is : List α) (f : Formula α) (sat : f.Sat) :
    ∃ x, States (collect p xs is f) x ∧ f.Holds x := by
  induction is generalizing f with
  | nil =>
    obtain ⟨x,hx⟩ := sat
    exact ⟨x, by simp [States,collect], hx⟩
  | cons i is ih =>
    obtain ⟨t,ht,ok⟩ := hp _ ((slice_sat full i f).mpr sat)
    obtain ⟨x,hx,rfl⟩ := (slice_iff full i f t).mp ok
    obtain ⟨y,hr,hy⟩ := ih (f.and (pin i (p (slice xs i f))))
      ⟨x,hx,(pin_iff _ _ _).mpr ht⟩
    refine ⟨y,?_,hy.1⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact (pin_iff _ _ y).mp hy.2
    exact hr a h

def produce (p : Picker) (xs : List α) (f : Formula α) :=
  if decideSat xs f then some (collect p xs xs f) else none

theorem produce_none (p : Picker) (full : ∀ i, i ∈ xs) (f : Formula α) :
    produce p xs f = none ↔ ¬f.Sat := by
  simp [produce,← decideSat_iff xs f full]

theorem produce_verified (hp : Picks p) (full : ∀ i, i ∈ xs)
    {f : Formula α} {r : Record α} (ok : produce p xs f = some r) :
    verify xs f r = true := by
  unfold produce at ok
  split at ok
  · rename_i h
    cases ok
    exact (verify_iff full _ _).mpr ⟨collect_tags ..,
      collect_sound hp full _ _ ((decideSat_iff _ _ full).mp h)⟩
  contradiction

theorem produce_exact (hp : Picks p) (full : ∀ i, i ∈ xs) (f : Formula α) :
    f.Sat ↔ ∃ r, produce p xs f = some r ∧ (∃! x, States r x) ∧
      ∀ x, States r x → f.Holds x ∧ ∀ i, IsAlgebraic ℚ (x i) := by
  constructor
  · intro h
    cases e : produce p xs f with
    | none => exact False.elim ((produce_none _ full _).mp e h)
    | some r =>
      have ok := produce_verified hp full e
      have tags := ((verify_iff full _ _).mp ok).1
      obtain ⟨un,sat⟩ := verified full ok
      exact ⟨r,rfl,un,fun x hx => ⟨sat x hx,hx.algebraic (by rwa [tags])⟩⟩
  rintro ⟨r,_,⟨x,hx,_⟩,ok⟩
  exact ⟨x,(ok x hx).1⟩

assert_kernel_only collect_tags
assert_kernel_only collect_sound
assert_kernel_only produce_none
assert_kernel_only produce_verified
assert_kernel_only produce_exact
end TetraStereo.Combinatorics.Universal.Choice
