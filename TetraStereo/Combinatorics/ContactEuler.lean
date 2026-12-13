import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Basic
import TetraStereo.KernelOnly

/-! # Signed incidence cancellation and even degrees

An edge list admits a sign for every occurrence making the incidence sum
zero exactly when all its vertex degrees are even. The proof contracts
two incident edges, then expands the resulting orientation at their original
positions. Loops count twice toward degree and contribute zero incidence.

When a bit selects one of two possible edges, the parity check at a vertex
has coefficient equal to the XOR of the two incidence parities there.
-/

namespace TetraStereo.Combinatorics.ContactEuler

variable {V : Type*} [DecidableEq V]

def unit (a v : V) : ℕ := if a = v then 1 else 0

def incidence (e : V × V) (v : V) : ℤ := (unit e.1 v : ℤ) - unit e.2 v

def degree : List (V × V) → V → ℕ
  | [], _ => 0
  | e :: es, v => unit e.1 v + unit e.2 v + degree es v

def Sign (s : ℤ) : Prop := s = 1 ∨ s = -1

/-- Recursive form of a signed sum with prescribed value f at every vertex. -/
def Signed : List (V × V) → (V → ℤ) → Prop
  | [], f => ∀ v, f v = 0
  | e :: es, f => ∃ s, Sign s ∧ ∃ g, Signed es g ∧ ∀ v, f v = s * incidence e v + g v

/-- Explicit integer sign list aligned with the original edge order. -/
def Balanced (es : List (V × V)) : Prop :=
  ∃ signs : List ℤ, signs.length = es.length ∧ (∀ s ∈ signs, Sign s) ∧
    ∀ v, (List.zipWith (fun s e => s * incidence e v) signs es).sum = 0

theorem signed_iff_list (es : List (V × V)) (f : V → ℤ) :
    Signed es f ↔ ∃ signs : List ℤ, signs.length = es.length ∧ (∀ s ∈ signs, Sign s) ∧
      ∀ v, f v = (List.zipWith (fun s e => s * incidence e v) signs es).sum := by
  induction es generalizing f with
  | nil => simp [Signed]
  | cons e es ih =>
    constructor
    · rintro ⟨s, hs, g, hg, eq⟩
      obtain ⟨L, len, valid, val⟩ := (ih g).mp hg
      refine ⟨s :: L, by simp [len], List.forall_mem_cons.mpr ⟨hs, valid⟩, ?_⟩
      intro v
      simpa [val v] using eq v
    · rintro ⟨L, len, valid, eq⟩
      cases L with
      | nil => simp at len
      | cons s L =>
        obtain ⟨hs, rest⟩ := List.forall_mem_cons.mp valid
        let g := fun v => (List.zipWith (fun t edge => t * incidence edge v) L es).sum
        refine ⟨s, hs, g, (ih g).mpr ⟨L, by simpa using len, rest, fun _ => rfl⟩, ?_⟩
        intro v
        simpa [g] using eq v

theorem signed_parity {es : List (V × V)} {f : V → ℤ} (h : Signed es f) (v : V) :
    f v % 2 = (degree es v : ℤ) % 2 := by
  induction es generalizing f with
  | nil => rw [h v, degree]; rfl
  | cons e es ih =>
    obtain ⟨s, hs, g, hg, eq⟩ := h
    have rest := ih hg
    rw [eq, degree, incidence]
    rcases hs with rfl | rfl <;> omega

/-- Extract an incident edge from an odd degree. The continuation restores
it in its original position with either desired orientation. -/
private theorem extract (b : V) (es : List (V × V)) (odd : degree es b % 2 = 1) :
    ∃ (c : V) (rest : List (V × V)), rest.length + 1 = es.length ∧
      (∀ v, degree es v = unit b v + unit c v + degree rest v) ∧
      ∀ s, Sign s → ∀ f, Signed rest f →
        Signed es (fun v => s * incidence (b, c) v + f v) := by
  induction es with
  | nil => simp [degree] at odd
  | cons e es ih =>
    obtain ⟨a, c⟩ := e
    by_cases ab : a = b
    · subst a
      exact ⟨c, es, rfl, fun _ => rfl, fun s hs f hf => ⟨s, hs, f, hf, fun _ => rfl⟩⟩
    by_cases cb : c = b
    · subst c
      refine ⟨a, es, rfl, ?_, ?_⟩
      · intro v
        simp [degree, add_comm (unit a v) (unit b v)]
      · intro s hs f hf
        refine ⟨-s, ?_, f, hf, ?_⟩
        · unfold Sign at *
          omega
        · intro v
          change s * incidence (b, a) v + f v = -s * incidence (a, b) v + f v
          simp [incidence, neg_mul, mul_sub]
          omega
    · have tail : degree es b % 2 = 1 := by simpa [degree, unit, ab, cb] using odd
      obtain ⟨w, rest, len, deg, put⟩ := ih tail
      refine ⟨w, (a, c) :: rest, by simp [len], ?_, ?_⟩
      · intro v
        simp only [degree, deg v]
        omega
      · intro s hs f hf
        obtain ⟨t, ht, g, hg, eq⟩ := hf
        refine ⟨t, ht, _, put s hs g hg, ?_⟩
        intro v
        dsimp only
        rw [eq v, add_left_comm]

/-- Contract a through path a-b-c to a-c. The two copies of b disappear
from the degree and cancel in the signed incidence sum. -/
theorem orient (es : List (V × V)) (even : ∀ v, degree es v % 2 = 0) :
    Signed es (fun _ => 0) := by
  suffices ∀ n, ∀ L : List (V × V), L.length ≤ n → (∀ v, degree L v % 2 = 0) →
      Signed L (fun _ => 0) from this es.length es le_rfl even
  intro n
  induction n with
  | zero =>
    intro L len _
    have eq : L = [] := by simpa using len
    subst L
    exact fun _ => rfl
  | succ n ih =>
    intro L len ok
    cases L with
    | nil => exact fun _ => rfl
    | cons e tail =>
      obtain ⟨a, b⟩ := e
      rw [List.length_cons] at len
      by_cases ab : a = b
      · subst a
        have ht : ∀ v, degree tail v % 2 = 0 := by
          intro v
          have h := ok v
          simp only [degree] at h
          omega
        exact ⟨1, Or.inl rfl, _, ih tail (by omega) ht, fun v => by simp [incidence]⟩
      · have odd : degree tail b % 2 = 1 := by
          have h := ok b
          simp [degree, unit, ab] at h
          omega
        obtain ⟨c, rest, shorter, deg, put⟩ := extract b tail odd
        have next : ∀ v, degree ((a, c) :: rest) v % 2 = 0 := by
          intro v
          have h := ok v
          simp only [degree, deg v] at h ⊢
          omega
        obtain ⟨s, hs, f, hf, eq⟩ := ih ((a, c) :: rest) (by simp; omega) next
        refine ⟨s, hs, _, put s hs f hf, ?_⟩
        intro v
        have h := eq v
        simp only [incidence] at h ⊢
        rcases hs with rfl | rfl <;> omega

theorem balanced_iff_even (es : List (V × V)) :
    Balanced es ↔ ∀ v, Even (degree es v) := by
  have cert : Balanced es ↔ Signed es (fun _ => 0) := by
    rw [signed_iff_list]
    simp only [Balanced, show ∀ z : ℤ, (0 = z ↔ z = 0) from fun _ => eq_comm]
  rw [cert]
  constructor
  · intro h v
    have eq := signed_parity h v
    rw [Nat.even_iff]
    omega
  · intro h
    exact orient es (fun v => Nat.even_iff.mp (h v))

section Choices

variable {J : Type*}

/-- A labelled pair of candidates, in order for false and true. -/
abbrev Choice (J V : Type*) := J × (V × V) × (V × V)

def edges (L : List (Choice J V)) (w : J → Bool) : List (V × V) :=
  L.map (fun c => if w c.1 then c.2.2 else c.2.1)

def bit (n : ℕ) : Bool := decide (n % 2 = 1)

private theorem bit_add (m n : ℕ) : bit (m + n) = (bit m ^^ bit n) := by
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h <;>
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with k | k <;>
    simp [bit, h, k] <;> omega

def endpoint (e : V × V) (v : V) := bit (unit e.1 v + unit e.2 v)

/-- The parity change from switching one occurrence to its second edge. -/
def column (c : Choice J V) (v : V) : Bool :=
  endpoint c.2.1 v ^^ endpoint c.2.2 v

theorem column_supported (c : Choice J V) (v : V) (h : column c v = true) :
    c.2.1.1 = v ∨ c.2.1.2 = v ∨ c.2.2.1 = v ∨ c.2.2.2 = v := by
  by_contra no
  simp only [not_or] at no
  simp [column, endpoint, unit, bit, no.1, no.2.1, no.2.2.1, no.2.2.2] at h

/-- Binary linear check at v, allowing any number of occurrences of a label. -/
def check (w : J → Bool) (v : V) : List (Choice J V) → Bool
  | [] => false
  | c :: L => (w c.1 && column c v) ^^ check w v L

private theorem choose_xor : ∀ a b t r s : Bool,
    ((if t then b else a) ^^ (r ^^ s)) =
    ((a ^^ r) ^^ ((t && (a ^^ b)) ^^ s)) := by decide

theorem degree_affine (L : List (Choice J V)) (w : J → Bool) (v : V) :
    bit (degree (edges L w) v) =
      (bit (degree (edges L (fun _ => false)) v) ^^ check w v L) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    have cons (t : J → Bool) : edges (c :: L) t =
        (if t c.1 then c.2.2 else c.2.1) :: edges L t := rfl
    have choose : endpoint (if w c.1 then c.2.2 else c.2.1) v =
        (if w c.1 then endpoint c.2.2 v else endpoint c.2.1 v) := by split <;> rfl
    rw [cons, cons, degree, degree, bit_add, ih, bit_add (unit _ _ + unit _ _), check, column]
    exact (congrArg (fun b => b ^^ (bit (degree (edges L (fun _ => false)) v) ^^ check w v L))
      choose).trans (choose_xor _ _ _ _ _)

/-- The target syndrome is the degree parity of the all-false selection. -/
theorem balanced_iff_checks (L : List (Choice J V)) (w : J → Bool) :
    Balanced (edges L w) ↔ ∀ v, check w v L = bit (degree (edges L (fun _ => false)) v) := by
  rw [balanced_iff_even]
  apply forall_congr'
  intro v
  have even (n : ℕ) : Even n ↔ bit n = false := by
    simp only [Nat.even_iff, bit, decide_eq_false_iff_not]
    omega
  rw [even, degree_affine]
  exact (show ∀ a b : Bool, (a ^^ b) = false ↔ b = a by decide) _ _

end Choices

assert_kernel_only TetraStereo.Combinatorics.ContactEuler.signed_iff_list
assert_kernel_only TetraStereo.Combinatorics.ContactEuler.signed_parity
assert_kernel_only TetraStereo.Combinatorics.ContactEuler.orient
assert_kernel_only TetraStereo.Combinatorics.ContactEuler.balanced_iff_even
assert_kernel_only TetraStereo.Combinatorics.ContactEuler.column_supported
assert_kernel_only TetraStereo.Combinatorics.ContactEuler.degree_affine
assert_kernel_only TetraStereo.Combinatorics.ContactEuler.balanced_iff_checks

end TetraStereo.Combinatorics.ContactEuler
