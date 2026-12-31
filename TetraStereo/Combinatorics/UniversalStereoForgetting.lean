import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.UniversalOrbitTensorRectangles

/-!
# What a chemical answer permits us to forget

A request specifies geometry constraints, a relation to accessible measurements
and a finite menu of answers. Each answer can require several stereo tests on
one placement. If a simultaneous determination will be queried, include the
whole conjunction as a menu entry. Keep one projected formula per answer. The extra outcome `none`
means there is a placement but no menu entry matches. An infeasible record has
no outcome at all.

Exactness is relative to the declared readout and the allowed follow-up tests.
We compare formulas by a decision procedure for equal denotations. Formula
syntax, multiplicities and placements themselves are immaterial to this query.
-/

set_option autoImplicit false
namespace TetraStereo.Combinatorics.UniversalStereo.Forgetting

open HexagonStrip Universal Universal.Choice.Orbit.Cut

variable {I A Y Z : Type}

/-- The measurement relation can constrain the same coordinates as the stereo tests. -/
structure Request (I Y A : Type) where
  base : List (Constraint I)
  measure : Formula (Coord I ⊕ Y)
  asks : A → List (Constraint I)

def Matches (m : Request I Y A) (p : I → V) (a : A) : Prop :=
  ∀ c ∈ m.asks a, c.Holds p

def Outcome (m : Request I Y A) (p : I → V) : Option A → Prop
  | some a => Matches m p a
  | none => ¬ ∃ a, Matches m p a

def Attainable (m : Request I Y A) (a : Option A) (y : Y → ℝ) : Prop :=
  ∃ p, Realizes m.base p ∧ m.measure.Holds (Sum.elim (encode p) y) ∧ Outcome m p a

/-- A complete answer after a later restriction is the set of all possible
outcomes. The same y and the same placement must serve the whole conjunction. -/
def Answers (m : Request I Y A) (q : Formula Y) : Set (Option A) :=
  {a | ∃ y, Attainable m a y ∧ q.Holds y}

theorem feasible_iff (m : Request I Y A) (y : Y → ℝ) :
    (∃ a, Attainable m a y) ↔ ∃ p, Realizes m.base p ∧ m.measure.Holds (Sum.elim (encode p) y) := by
  constructor
  · rintro ⟨_, p, h, r, _⟩
    exact ⟨p, h, r⟩
  rintro ⟨p, h, r⟩
  by_cases b : ∃ a, Matches m p a
  · obtain ⟨a, ha⟩ := b
    exact ⟨some a, p, h, r, ha⟩
  exact ⟨none, p, h, r, b⟩

def menu (as : List A) : List (Option A) := none :: as.map some

theorem menu_full {as : List A} (ha : ∀ a, a ∈ as) : ∀ a, a ∈ menu as := by
  intro a
  cases a <;> simp [menu, ha]

def test (m : Request I Y A) (a : A) : Formula (Coord I) :=
  .all (m.asks a) fun c => c.compile position

def selectF (as : List A) (m : Request I Y A) : Option A → Formula (Coord I)
  | some a => test m a
  | none => (Formula.any as (test m)).not

theorem select_iff {as : List A} (ha : ∀ a, a ∈ as) (m : Request I Y A)
    (a : Option A) (x : Coord I → ℝ) :
    (selectF as m a).Holds x ↔ Outcome m (decode x) a := by
  cases a <;> simp only [selectF, test, Formula.Holds, Formula.holds_any, Formula.holds_all,
    Constraint.compile_iff, ha, true_and, Outcome, Matches] <;> rfl

abbrev Table (Y B : Type) := B → Formula Y

section Compile
variable [DecidableEq I] [DecidableEq Y]
variable {atoms : List I} {ys : List Y} {as : List A}
variable (hi : ∀ i, i ∈ atoms) (hy : ∀ j, j ∈ ys) (ha : ∀ a, a ∈ as)

/-- The executable table has no atom-coordinate variables even when Y is empty. -/
def table (atoms : List I) (ys : List Y) (as : List A) (m : Request I Y A) :
    Table Y (Option A) := fun a =>
  projectLeft (coordinates atoms) ys
    ((((compile atoms m.base).and (selectF as m a)).rename Sum.inl).and m.measure)

include hi hy ha in
theorem table_iff (m : Request I Y A) (a : Option A) (y : Y → ℝ) :
    (table atoms ys as m a).Holds y ↔ Attainable m a y := by
  rw [table, projectLeft_iff _ (covers_coordinates atoms hi) hy]
  constructor
  · rintro ⟨x, hx⟩
    rw [Formula.Holds, Formula.holds_rename, Formula.Holds,
      compile_iff _ _ _ hi, select_iff ha] at hx
    exact ⟨decode x, hx.1.1, hx.2, hx.1.2⟩
  rintro ⟨p, hp, hm, ho⟩
  refine ⟨encode p, ?_⟩
  rw [Formula.Holds, Formula.holds_rename, Formula.Holds,
    compile_iff _ _ _ hi, select_iff ha]
  change (Realizes _ (decode (encode p)) ∧ Outcome _ (decode (encode p)) _) ∧ _
  rw [decode_encode]
  exact ⟨⟨hp, ho⟩, hm⟩

end Compile

variable {B : Type} {ys : List Y} {bs : List B}

def query [DecidableEq Y] (ys : List Y) (t : Table Y B) (a : B) (q : Formula Y) :=
  decideSat ys ((t a).and q)

def diff (f g : Formula Y) := (f.and g.not).or (g.and f.not)

def same [DecidableEq Y] (ys : List Y) (bs : List B) (t u : Table Y B) : Bool :=
  !(decideSat ys (.any bs fun a => diff (t a) (u a)))

section Comparison
variable [DecidableEq Y] (hy : ∀ j, j ∈ ys) (hb : ∀ b, b ∈ bs)

include hy hb in
theorem same_iff (t u : Table Y B) :
    same ys bs t u = true ↔ ∀ a y, (t a).Holds y ↔ (u a).Holds y := by
  rw [same, Bool.not_eq_true', reject_iff _ _ hy]
  simp only [Formula.holds_any, hb, true_and, diff, Formula.Holds, not_exists]
  constructor
  · intro h a y
    specialize h y a
    tauto
  · intro h y a
    rw [h a y]
    tauto

include hy in
theorem query_iff [DecidableEq I] {atoms : List I} {as : List A}
    (hi : ∀ i, i ∈ atoms) (ha : ∀ a, a ∈ as) (m : Request I Y A)
    (a : Option A) (q : Formula Y) :
    query ys (table atoms ys as m) a q = true ↔ a ∈ Answers m q := by
  rw [query, decideSat_iff _ _ hy]
  simp only [Formula.Sat, Formula.Holds, table_iff hi hy ha, Answers, Set.mem_setOf_eq]

include hy hb in
/-- If two tables differ, just two candidate tests per label suffice.
This needs neither the coordinates of a distinguishing point nor a rational
sample in the difference. Even a missing boundary point matters. -/
theorem separate_iff (t u : Table Y B) :
    same ys bs t u = false ↔
      ∃ a, query ys t a (u a).not = true ∨ query ys u a (t a).not = true := by
  rw [same, Bool.not_eq_false', decideSat_iff _ _ hy]
  simp only [Formula.Sat, Formula.holds_any, hb, true_and, diff, Formula.Holds,
    query, decideSat_iff _ _ hy]
  constructor
  · rintro ⟨y, a, h | h⟩
    · exact ⟨a, .inl ⟨y, h⟩⟩
    exact ⟨a, .inr ⟨y, h⟩⟩
  rintro ⟨a, ⟨y, h⟩ | ⟨y, h⟩⟩
  · exact ⟨y, a, .inl h⟩
  exact ⟨y, a, .inr h⟩

end Comparison

section Exact
variable [DecidableEq I] [DecidableEq Y]
variable {atoms : List I} {as : List A}
variable (hi : ∀ i, i ∈ atoms) (hy : ∀ j, j ∈ ys) (ha : ∀ a, a ∈ as)
include hi hy ha

/-- Exact semantic equality of stored codes is the coarsest distinction that
preserves every allowed future answer. The reverse direction uses a legal
polynomial continuation, even for a real singleton at an irrational value. -/
theorem exact_iff (m n : Request I Y A) :
    same ys (menu as) (table atoms ys as m) (table atoms ys as n) = true ↔
      ∀ q, Answers m q = Answers n q := by
  rw [same_iff hy (menu_full ha)]
  simp only [table_iff hi hy ha]
  constructor
  · intro e q
    ext a
    simp only [Answers, Set.mem_setOf_eq, e]
  intro e a y
  constructor
  · intro h
    by_contra hn
    have u : a ∈ Answers m (table atoms ys as n a).not :=
      ⟨y, h, fun v => hn ((table_iff hi hy ha n a y).mp v)⟩
    rw [e] at u
    obtain ⟨z, hz, hu⟩ := u
    exact hu ((table_iff hi hy ha n a z).mpr hz)
  intro h
  by_contra hm
  have u : a ∈ Answers n (table atoms ys as m a).not :=
    ⟨y, h, fun v => hm ((table_iff hi hy ha m a y).mp v)⟩
  rw [← e] at u
  obtain ⟨z, hz, hu⟩ := u
  exact hu ((table_iff hi hy ha m a z).mpr hz)

theorem necessary {Code : Type} (pack : Request I Y A → Code)
    (read : Code → Formula Y → Set (Option A))
    (correct : ∀ m q, read (pack m) q = Answers m q) {m n : Request I Y A}
    (h : pack m = pack n) :
    same ys (menu as) (table atoms ys as m) (table atoms ys as n) = true := by
  apply (exact_iff hi hy ha m n).mpr
  intro q
  rw [← correct, ← correct, h]

end Exact

/-- A materialized list contains only outcome keys and projected formulas.
It has no reference back to atoms, the placement, or the original request. -/
abbrev Packet (Y B : Type) := List (B × Formula Y)

def store (bs : List B) (t : Table Y B) : Packet Y B := bs.map fun b => (b, t b)

def load [DecidableEq B] : Packet Y B → Table Y B
  | [], _ => .bot
  | (b, f) :: rest, a => if b = a then f else load rest a

theorem load_store [DecidableEq B] (hb : ∀ b, b ∈ bs) (t : Table Y B) :
    load (store bs t) = t := by
  funext a
  have h := hb a
  clear hb
  induction bs with
  | nil => exact (List.not_mem_nil h).elim
  | cons b bs ih =>
    simp only [store, List.map_cons, load]
    split
    · subst b
      rfl
    · exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ‹b ≠ a›))

section Storage
variable [DecidableEq I] [DecidableEq Y] [DecidableEq A]
variable {atoms : List I} {as : List A}
variable (hi : ∀ i, i ∈ atoms) (hy : ∀ j, j ∈ ys) (ha : ∀ a, a ∈ as)

def save (atoms : List I) (ys : List Y) (as : List A) (m : Request I Y A) :=
  store (menu as) (table atoms ys as m)

include hi hy ha

theorem saved_query_iff (m : Request I Y A) (a : Option A) (q : Formula Y) :
    query ys (load (save atoms ys as m)) a q = true ↔ a ∈ Answers m q := by
  rw [save, load_store (menu_full ha), query_iff hy hi ha]

theorem saved_same_iff (m n : Request I Y A) :
    same ys (menu as) (load (save atoms ys as m)) (load (save atoms ys as n)) = true ↔
      ∀ q, Answers m q = Answers n q := by
  rw [save, save, load_store (menu_full ha), load_store (menu_full ha), exact_iff hi hy ha]

end Storage

assert_kernel_only load_store
assert_kernel_only saved_query_iff
assert_kernel_only saved_same_iff
assert_kernel_only feasible_iff
assert_kernel_only menu_full
assert_kernel_only select_iff
assert_kernel_only table_iff
assert_kernel_only query_iff
assert_kernel_only same_iff
assert_kernel_only separate_iff
assert_kernel_only exact_iff
assert_kernel_only necessary

end TetraStereo.Combinatorics.UniversalStereo.Forgetting
