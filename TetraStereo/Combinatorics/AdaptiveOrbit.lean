import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic
import TetraStereo.KernelOnly

/-! # Exact adaptive measurements on an additive group

If equality of each reading and equality of the target are preserved by
right translation, determining the target at a single reference state is
equivalent to determining it on the whole group. Every realized path in
an exact deterministic decision tree therefore supplies a fixed schedule
that suffices everywhere. Conversely, any determining schedule can be
implemented by a tree that follows it for every state.
-/

namespace TetraStereo.Combinatorics.AdaptiveOrbit

variable {A I Z : Type*} {Y : I → Type*}

/-- The fibres of a map are preserved as an equivalence relation by translation. -/
def Invariant [Add A] (f : A → Z) : Prop :=
  ∀ x y t, f x = f y → f (x + t) = f (y + t)

/-- Matching the selected readings at a given state fixes the target there. -/
def DeterminesAt (O : (i : I) → A → Y i) (T : A → Z) (S : Set I) (x : A) : Prop :=
  ∀ y, (∀ i ∈ S, O i x = O i y) → T x = T y

def Determines (O : (i : I) → A → Y i) (T : A → Z) (S : Set I) : Prop :=
  ∀ x, DeterminesAt O T S x

variable {O : (i : I) → A → Y i} {T : A → Z}

/-- Translate the first of two states to the reference, then translate back.
No commutativity or finiteness assumption is needed. -/
theorem determines_iff_at [AddGroup A] (S : Set I) (x : A)
    (obs : ∀ i ∈ S, Invariant (O i)) (target : Invariant T) :
    Determines O T S ↔ DeterminesAt O T S x := by
  refine ⟨fun h => h x, ?_⟩
  intro hx a b same
  let t := -a + x
  have move : a + t = x := by
    dsimp [t]
    rw [← add_assoc, add_neg_cancel, zero_add]
  rw [← move] at hx
  have shifted := hx (b + t) (fun i hi => obs i hi a b t (same i hi))
  simpa only [add_neg_cancel_right] using target _ _ (-t) shifted

/-- A query chooses the continuation from that sensor's own answer type. -/
inductive Tree (Y : I → Type*) (Z : Type*) where
  | leaf (z : Z)
  | ask (i : I) (next : Y i → Tree Y Z)

def run (O : (i : I) → A → Y i) (x : A) : Tree Y Z → Z
  | .leaf z => z
  | .ask i next => run O x (next (O i x))

/-- Ordered queries, counting repeated readings separately. -/
def path (O : (i : I) → A → Y i) (x : A) : Tree Y Z → List I
  | .leaf _ => []
  | .ask i next => i :: path O x (next (O i x))

/-- Matching the readings on the reference path forces the same path and output. -/
theorem path_stable (D : Tree Y Z) (x y : A)
    (same : ∀ i ∈ path O x D, O i x = O i y) :
    path O x D = path O y D ∧ run O x D = run O y D := by
  induction D with
  | leaf z => exact ⟨rfl, rfl⟩
  | ask i next ih =>
    simp only [path, run] at same ⊢
    have first := same i List.mem_cons_self
    have rest := ih (O i x) (fun j hj => same j (List.mem_cons_of_mem i hj))
    rw [← first]
    exact ⟨congrArg (List.cons i) rest.1, rest.2⟩

/-- Each individual path of an exact strategy determines the target globally. -/
theorem path_determines [AddGroup A] (obs : ∀ i, Invariant (O i))
    (target : Invariant T) (D : Tree Y Z) (exactD : ∀ x, run O x D = T x) (x : A) :
    Determines O T {i | i ∈ path O x D} := by
  apply (determines_iff_at _ x (fun i _ => obs i) target).mpr
  intro y same
  rw [← exactD x, ← exactD y]
  exact (path_stable D x y same).2

/-- Build a fixed schedule recursively, restricting the admissible states to
the observed answer at each query. Unreachable leaves may output any default. -/
private theorem restricted_tree (O : (i : I) → A → Y i) (T : A → Z) (defaultZ : Z)
    (s : List I) (valid : A → Prop)
    (det : ∀ x y, valid x → valid y → (∀ i ∈ s, O i x = O i y) → T x = T y) :
    ∃ D : Tree Y Z, (∀ x, valid x → run O x D = T x) ∧ ∀ x, path O x D = s := by
  induction s generalizing valid with
  | nil =>
    by_cases existsValid : ∃ x, valid x
    · obtain ⟨x, hx⟩ := existsValid
      exact ⟨.leaf (T x), fun y hy => det x y hx hy (by simp), fun _ => rfl⟩
    · exact ⟨.leaf defaultZ, fun x hx => (existsValid ⟨x, hx⟩).elim, fun _ => rfl⟩
  | cons i s ih =>
    have branch (a : Y i) : ∃ D : Tree Y Z,
        (∀ x, (valid x ∧ O i x = a) → run O x D = T x) ∧ ∀ x, path O x D = s := by
      apply ih (fun x => valid x ∧ O i x = a)
      intro x y hx hy same
      apply det x y hx.1 hy.1
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hx.2.trans hy.2.symm
      · exact same j hj
    refine ⟨.ask i (fun a => Classical.choose (branch a)), ?_, ?_⟩
    · intro x hx
      exact (Classical.choose_spec (branch (O i x))).1 x ⟨hx, rfl⟩
    · intro x
      exact congrArg (List.cons i) ((Classical.choose_spec (branch (O i x))).2 x)

/-- A determining schedule has an exact implementation with that same
query sequence on every state. -/
theorem fixed_tree [Nonempty A] (s : List I) (det : Determines O T {i | i ∈ s}) :
    ∃ D : Tree Y Z, (∀ x, run O x D = T x) ∧ ∀ x, path O x D = s := by
  obtain ⟨x⟩ := ‹Nonempty A›
  obtain ⟨D, correct, queries⟩ :=
    restricted_tree O T (T x) s (fun _ => True) (fun a b _ _ => det a b)
  exact ⟨D, fun y => correct y trivial, queries⟩

/-- Any restriction on query lists works, including length, costs and ordering.
An exact adaptive strategy satisfying it everywhere exists precisely when a
single allowed list determines the target. -/
theorem adaptive_iff_fixed [AddGroup A] (obs : ∀ i, Invariant (O i))
    (target : Invariant T) (allowed : List I → Prop) :
    (∃ D : Tree Y Z, (∀ x, run O x D = T x) ∧ ∀ x, allowed (path O x D)) ↔
    ∃ s : List I, allowed s ∧ Determines O T {i | i ∈ s} := by
  constructor
  · rintro ⟨D, correct, feasible⟩
    exact ⟨path O 0 D, feasible 0, path_determines obs target D correct 0⟩
  · rintro ⟨s, feasible, det⟩
    obtain ⟨D, correct, queries⟩ := fixed_tree s det
    exact ⟨D, correct, fun x => by rw [queries]; exact feasible⟩

theorem budget_iff_fixed [AddGroup A] (obs : ∀ i, Invariant (O i))
    (target : Invariant T) (n : ℕ) :
    (∃ D : Tree Y Z, (∀ x, run O x D = T x) ∧ ∀ x, (path O x D).length ≤ n) ↔
    ∃ s : List I, s.length ≤ n ∧ Determines O T {i | i ∈ s} :=
  adaptive_iff_fixed obs target (fun s => s.length ≤ n)

assert_kernel_only TetraStereo.Combinatorics.AdaptiveOrbit.determines_iff_at
assert_kernel_only TetraStereo.Combinatorics.AdaptiveOrbit.path_stable
assert_kernel_only TetraStereo.Combinatorics.AdaptiveOrbit.path_determines
assert_kernel_only TetraStereo.Combinatorics.AdaptiveOrbit.fixed_tree
assert_kernel_only TetraStereo.Combinatorics.AdaptiveOrbit.adaptive_iff_fixed
assert_kernel_only TetraStereo.Combinatorics.AdaptiveOrbit.budget_iff_fixed

end TetraStereo.Combinatorics.AdaptiveOrbit
