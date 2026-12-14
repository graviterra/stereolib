import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Span.Defs
import TetraStereo.KernelOnly

/-! # Splicing free internal signs

After aligning the two copies of each internal sign, each has one entry
in each of two blocks. We assume closure under individual internal flips.
We do not derive this hypothesis from a graph or a rank test.
-/

namespace TetraStereo.Combinatorics.ContactSignSplice

variable {E I : Type*}

abbrev Table (E I : Type*) := Set ((E → Bool) × (I → Bool))

def ends (S : Table E I) : Set (E → Bool) := {x | ∃ y, (x, y) ∈ S}

variable {S : Table E I} [DecidableEq I]

def Free (S : Table E I) : Prop :=
  ∀ x y, (x, y) ∈ S → ∀ i, (x, Function.update y i (!y i)) ∈ S

theorem Free.setBit (h : Free S) {x y} (a : (x, y) ∈ S) (i : I) (b : Bool) :
    (x, Function.update y i b) ∈ S := by
  by_cases e : b = y i
  · simpa [e] using a
  · have f : b = !y i := by cases b <;> cases t : y i <;> simp_all
    rw [f]
    exact h x y a i

theorem Free.fill [Fintype I] (h : Free S) {x} (a : x ∈ ends S) (z : I → Bool) :
    (x, z) ∈ S := by
  obtain ⟨y, hy⟩ := a
  have cover (s : Finset I) : ∃ w, (x, w) ∈ S ∧ ∀ j ∈ s, w j = z j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨y, hy, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨w, hw, eq⟩ := ih
      refine ⟨_, h.setBit hw i (z i), ?_⟩
      intro j hj
      by_cases e : j = i
      · subst j; exact Function.update_self ..
      · rw [Function.update_of_ne e]
        exact eq j ((Finset.mem_insert.mp hj).resolve_left e)
  obtain ⟨w, hw, eq⟩ := cover Finset.univ
  rwa [show z = w from funext fun j => (eq j (Finset.mem_univ j)).symm]

theorem Free.product [Fintype I] (h : Free S) : S = ends S ×ˢ Set.univ := by
  ext ⟨x, y⟩
  exact ⟨fun a => ⟨⟨y, a⟩, trivial⟩, fun a => h.fill a.1 y⟩

/-- True denotes a negative sign. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

def delta (x y : E → Bool) : E → ℤ := fun i => (sign (x i) - sign (y i)) / 2

theorem twice_delta (x y : E → Bool) (i : E) :
    2 * delta x y i = sign (x i) - sign (y i) := by
  unfold delta
  cases x i <;> cases y i <;> decide

abbrev Arms (E I : Type*) := (E → ℤ) × (I → ℤ) × (I → ℤ)

def full (S : Table E I) : Submodule ℤ (Arms E I) :=
  Submodule.span ℤ {v | ∃ x y a b, (x, a) ∈ S ∧ (y, b) ∈ S ∧
    v = (delta x y, delta a b, delta a b)}

def reduced (S : Table E I) : Submodule ℤ (E → ℤ) :=
  Submodule.span ℤ {v | ∃ x y, x ∈ ends S ∧ y ∈ ends S ∧ v = delta x y}

omit [DecidableEq I] in
theorem project {v : Arms E I} (a : v ∈ full S) :
    v.1 ∈ reduced S ∧ v.2.1 = v.2.2 := by
  unfold full at a
  induction a using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, y, b, c, hx, hy, rfl⟩ := hv
    exact ⟨Submodule.subset_span ⟨x, y, ⟨b, hx⟩, ⟨c, hy⟩, rfl⟩, rfl⟩
  | zero => exact ⟨(reduced S).zero_mem, rfl⟩
  | add u v _ _ hu hv =>
    exact ⟨(reduced S).add_mem hu.1 hv.1, congrArg₂ (· + ·) hu.2 hv.2⟩
  | smul r u _ hu =>
    exact ⟨(reduced S).smul_mem r hu.1, congrArg (r • ·) hu.2⟩

theorem Free.lift [Fintype I] (h : Free S) {v} (a : v ∈ reduced S) :
    (v, 0, 0) ∈ full S := by
  unfold reduced at a
  induction a using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, y, hx, hy, rfl⟩ := hv
    let w : I → Bool := fun _ => false
    exact Submodule.subset_span ⟨x, y, w, w, h.fill hx w, h.fill hy w, by
      simp [show delta w w = 0 by funext j; simp [delta]]⟩
  | zero => exact (full S).zero_mem
  | add u v _ _ hu hv => simpa using (full S).add_mem hu hv
  | smul r u _ hu => simpa using (full S).smul_mem r hu

/-- An internal flip contributes the same unit on its two incident arms. -/
theorem Free.unitPair [Fintype I] (h : Free S) (ne : S.Nonempty) (i : I) :
    let u : I → ℤ := fun j => if j = i then 1 else 0
    (0, u, u) ∈ full S := by
  obtain ⟨⟨x, y⟩, a⟩ := ne
  have hx : x ∈ ends S := ⟨y, a⟩
  let b : I → Bool := fun _ => false
  let c : I → Bool := fun j => decide (j = i)
  have eq : delta b c = fun j => if j = i then 1 else 0 := by
    funext j
    by_cases hj : j = i <;> simp [delta, b, c, hj, sign]
  exact Submodule.subset_span ⟨x, x, b, c, h.fill hx b, h.fill hx c, by
    rw [eq, show delta x x = 0 by funext j; simp [delta]]⟩

/-- The full lattice splits into the endpoint lattice and a free
integer summand with each internal coordinate repeated twice. -/
theorem Free.factor [Fintype I] (h : Free S) (ne : S.Nonempty) (v : Arms E I) :
    v ∈ full S ↔ v.1 ∈ reduced S ∧ v.2.1 = v.2.2 := by
  refine ⟨project, ?_⟩
  rcases v with ⟨x, y, z⟩
  rintro ⟨hx, hy⟩
  change y = z at hy
  subst z
  have pair (s : Finset I) :
      let w : I → ℤ := fun j => if j ∈ s then y j else 0
      (0, w, w) ∈ full S := by
    induction s using Finset.induction_on with
    | empty => simp; exact (full S).zero_mem
    | @insert i s hi ih =>
      let u : I → ℤ := fun j => if j = i then 1 else 0
      let w : I → ℤ := fun j => if j ∈ s then y j else 0
      have eq : (fun j => if j ∈ insert i s then y j else 0) = y i • u + w := by
        funext j
        rw [Pi.add_apply, Pi.smul_apply]
        by_cases e : j = i
        · subst j
          simp [u, w, hi]
        · simp [u, w, e]
      dsimp only
      rw [eq]
      simpa [u, w] using (full S).add_mem ((full S).smul_mem (y i) (h.unitPair ne i)) ih
  have all : (0, y, y) ∈ full S := by simpa using pair Finset.univ
  simpa using (full S).add_mem (h.lift hx) all

variable [Fintype E] [Fintype I]

/-- At every nonzero denominator, odd-sum integer witnesses exist on
exactly the same side of the parity test before and after splicing. -/
theorem Free.odd_iff (h : Free S) {d : ℤ} (hd : d ≠ 0) :
    (∃ v : Arms E I, d • v ∈ full S ∧
      ((∑ i, v.1 i) + (∑ i, v.2.1 i) + (∑ i, v.2.2 i)) % 2 = 1) ↔
    ∃ w : E → ℤ, d • w ∈ reduced S ∧ (∑ i, w i) % 2 = 1 := by
  constructor
  · rintro ⟨v, hv, odd⟩
    obtain ⟨hw, he⟩ := project hv
    refine ⟨v.1, hw, ?_⟩
    have eq : v.2.1 = v.2.2 := by
      funext i
      exact mul_left_cancel₀ hd (show d * v.2.1 i = d * v.2.2 i from congrFun he i)
    rw [eq] at odd
    omega
  · rintro ⟨w, hw, odd⟩
    refine ⟨(w, 0, 0), ?_, by simpa using odd⟩
    simpa using h.lift hw

end TetraStereo.Combinatorics.ContactSignSplice

assert_kernel_only TetraStereo.Combinatorics.ContactSignSplice.Free.setBit
assert_kernel_only TetraStereo.Combinatorics.ContactSignSplice.Free.fill
assert_kernel_only TetraStereo.Combinatorics.ContactSignSplice.Free.product
assert_kernel_only TetraStereo.Combinatorics.ContactSignSplice.twice_delta
assert_kernel_only TetraStereo.Combinatorics.ContactSignSplice.project
assert_kernel_only TetraStereo.Combinatorics.ContactSignSplice.Free.lift
assert_kernel_only TetraStereo.Combinatorics.ContactSignSplice.Free.unitPair
assert_kernel_only TetraStereo.Combinatorics.ContactSignSplice.Free.factor
assert_kernel_only TetraStereo.Combinatorics.ContactSignSplice.Free.odd_iff
