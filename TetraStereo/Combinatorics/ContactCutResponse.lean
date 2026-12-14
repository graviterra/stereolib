import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import TetraStereo.KernelOnly

/-! # Counting the words accepted across a cut

At fixed phases, each cut may identify the same population with a
different product. On each side a response takes r values in equal
numbers. The event for this cut fixes both responses. Containment in
the product of the two fibers suffices, and the events may overlap.
-/

namespace TetraStereo.Combinatorics.ContactCutResponse

open Finset

variable {A Ω : Type*} {r : ℕ}

/-- A response map has fibers of equal size. -/
def Uniform [Fintype A] (f : A → Fin r) : Prop :=
  ∀ i j, #{a | f a = i} = #{a | f a = j}

theorem fiber_size [Fintype A] {f : A → Fin r} (h : Uniform f) (i : Fin r) :
    #{a | f a = i} * r = Fintype.card A := by
  have eq := sum_card_fiberwise_eq_card_filter (univ : Finset A) univ f
  rw [sum_const_nat (fun j _ => h j i)] at eq
  simpa [Nat.mul_comm] using eq

/-- Each response alphabet is numbered independently by Fin r. The two
response maps and their target values may be different. -/
structure Cut (Ω : Type*) where
  left : Type
  right : Type
  [finiteLeft : Fintype left]
  [finiteRight : Fintype right]
  split : Ω ≃ left × right
  r : ℕ
  f : left → Fin r
  g : right → Fin r
  uniformF : Uniform f
  uniformG : Uniform g
  i : Fin r
  j : Fin r
  event : Finset Ω
  fixed : ∀ x ∈ event, f (split x).1 = i ∧ g (split x).2 = j

attribute [instance] Cut.finiteLeft Cut.finiteRight

variable [Fintype Ω]

theorem Cut.square_bound (c : Cut Ω) :
    c.event.card * c.r ^ 2 ≤ Fintype.card Ω := by
  have sub : c.event.map c.split.toEmbedding ⊆
      ({a | c.f a = c.i} : Finset c.left) ×ˢ ({b | c.g b = c.j} : Finset c.right) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    simpa using c.fixed x hx
  have bound := card_le_card sub
  rw [card_map, card_product] at bound
  refine (Nat.mul_le_mul_right _ bound).trans_eq ?_
  rw [pow_two, mul_mul_mul_comm, fiber_size c.uniformF c.i, fiber_size c.uniformG c.j,
      Fintype.card_congr c.split, Fintype.card_prod]

theorem Cut.density_bound [Nonempty Ω] (c : Cut Ω) :
    c.event.dens ≤ 1 / (c.r : ℚ≥0) ^ 2 := by
  have hr : 0 < c.r := c.i.pos
  have hΩ : 0 < (Fintype.card Ω : ℚ≥0) := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [dens, div_le_div_iff₀ hΩ (by positivity), one_mul]
  exact_mod_cast c.square_bound

/-- Universal inverse-square bound on any cover of a nonempty population. -/
theorem inverse_square {J : Type*} [Fintype J] [Nonempty Ω] (c : J → Cut Ω)
    (cover : ∀ x, ∃ j, x ∈ (c j).event) :
    1 ≤ ∑ j, 1 / ((c j).r : ℚ≥0) ^ 2 := by
  classical
  have all : univ.biUnion (fun j => (c j).event) = (univ : Finset Ω) := by
    ext x
    simpa using cover x
  calc
    1 = (univ.biUnion (fun j => (c j).event)).dens := by simp [all]
    _ ≤ ∑ j, (c j).event.dens := dens_biUnion_le
    _ ≤ _ := sum_le_sum fun j _ => (c j).density_bound

/-- Any response with at least two values restricts the cut to at most a quarter. -/
theorem Cut.quarter (c : Cut Ω) (hr : 2 ≤ c.r) :
    4 * c.event.card ≤ Fintype.card Ω := by
  have h : 4 ≤ c.r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hr hr
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ h).trans c.square_bound

variable {a b c : Cut Ω}

theorem three_count (cover : ∀ x, x ∈ a.event ∨ x ∈ b.event ∨ x ∈ c.event) :
    Fintype.card Ω ≤ a.event.card + b.event.card + c.event.card := by
  classical
  have all : univ ⊆ (a.event ∪ b.event) ∪ c.event := by
    intro x _
    simpa [or_assoc] using cover x
  rw [← card_univ]
  exact (card_le_card all).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem third_half (cover : ∀ x, x ∈ a.event ∨ x ∈ b.event ∨ x ∈ c.event)
    (ha : 2 ≤ a.r) (hb : 2 ≤ b.r) :
    Fintype.card Ω ≤ 2 * c.event.card := by
  have := three_count cover
  have := a.quarter ha
  have := b.quarter hb
  omega

/-- Every cut covering at least one third of the words has constant responses. -/
theorem Cut.constant_of_third [Nonempty Ω] (c : Cut Ω)
    (large : Fintype.card Ω ≤ 3 * c.event.card) : c.r = 1 := by
  have hc : 0 < c.r := c.i.pos
  have pos := Fintype.card_pos (α := Ω)
  by_contra h
  have := c.quarter (by omega)
  omega

/-- The cut with constant responses can be chosen to contain at least a
third of the population, so empty events cannot supply the witness. -/
theorem large_constant [Nonempty Ω]
    (cover : ∀ x, x ∈ a.event ∨ x ∈ b.event ∨ x ∈ c.event) :
    (a.r = 1 ∧ Fintype.card Ω ≤ 3 * a.event.card) ∨
    (b.r = 1 ∧ Fintype.card Ω ≤ 3 * b.event.card) ∨
    (c.r = 1 ∧ Fintype.card Ω ≤ 3 * c.event.card) := by
  have total := three_count cover
  by_cases ha : Fintype.card Ω ≤ 3 * a.event.card
  · exact Or.inl ⟨a.constant_of_third ha, ha⟩
  by_cases hb : Fintype.card Ω ≤ 3 * b.event.card
  · exact Or.inr (Or.inl ⟨b.constant_of_third hb, hb⟩)
  have hc : Fintype.card Ω ≤ 3 * c.event.card := by omega
  exact Or.inr (Or.inr ⟨c.constant_of_third hc, hc⟩)

theorem three_cuts [Nonempty Ω]
    (cover : ∀ x, x ∈ a.event ∨ x ∈ b.event ∨ x ∈ c.event) :
    a.r = 1 ∨ b.r = 1 ∨ c.r = 1 := by
  rcases large_constant cover with e | e | e
  · exact Or.inl e.1
  · exact Or.inr (Or.inl e.1)
  · exact Or.inr (Or.inr e.1)

/-- A surjective affine response has uniform fibers. Translate any one
fiber to any other by the difference of two preimages. -/
theorem uniform_affine [Fintype A] [AddCommGroup A] {K : Type*} [AddCommGroup K]
    (f : A → K) (number : K ≃ Fin r) (onto : Function.Surjective f)
    (affine : ∀ x y z, f (x - y + z) = f x - f y + f z) :
    Uniform (number ∘ f) := by
  intro i j
  obtain ⟨u, hu⟩ := onto (number.symm i)
  obtain ⟨v, hv⟩ := onto (number.symm j)
  apply card_bij' (fun x _ => x - u + v) (fun x _ => x - v + u)
  · intro x hx
    have eq : f x = f u := by
      rw [hu, Equiv.eq_symm_apply]
      exact (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by simp [affine, eq, hv]⟩
  · intro x hx
    have eq : f x = f v := by
      rw [hv, Equiv.eq_symm_apply]
      exact (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by simp [affine, eq, hu]⟩
  · intro x _
    simp
  · intro x _
    simp

section Binary

variable {I : Type*} [Nonempty I]

/-- Binary linear combinations of two candidate directions. -/
def combine (h k : I → Bool) (p : Bool × Bool) (i : I) :=
  (p.1 && h i) ^^ (p.2 && k i)

/-- Meeting the kernel of every coordinate test in a nonzero vector already
forces two independent directions. The set need not itself be a subspace. -/
theorem independent_directions (S : (I → Bool) → Prop)
    (meet : ∀ i, ∃ h, S h ∧ h i = false ∧ ∃ j, h j = true) :
    ∃ h k, S h ∧ S k ∧ Function.Injective (combine h k) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨h, hh, _, j, hj⟩ := meet i
  obtain ⟨k, hk, kj, l, kl⟩ := meet j
  refine ⟨h, k, hh, hk, ?_⟩
  rintro ⟨a, b⟩ ⟨c, d⟩ eq
  have ac : a = c := by simpa [combine, hj, kj] using congrFun eq j
  subst c
  have bd := congrFun eq l
  cases a <;> cases e : h l <;> simp [combine, kl, e] at bd <;> simp [bd]

/-- Three cuts for each coordinate test. If one response value identifies
an eligible direction in that kernel, the eligible set has binary rank
at least two. The index type can in particular be Fin 3. -/
theorem independent_cuts {W : I → Type*} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (S : (I → Bool) → Prop) (family : ∀ i, Fin 3 → Cut (W i))
    (cover : ∀ i x, x ∈ (family i 0).event ∨ x ∈ (family i 1).event ∨ x ∈ (family i 2).event)
    (eligible : ∀ i j, (family i j).r = 1 →
      Fintype.card (W i) ≤ 3 * (family i j).event.card →
      ∃ h, S h ∧ h i = false ∧ ∃ l, h l = true) :
    ∃ h k, S h ∧ S k ∧ Function.Injective (combine h k) := by
  apply independent_directions
  intro i
  rcases large_constant (cover i) with e | e | e
  · exact eligible i 0 e.1 e.2
  · exact eligible i 1 e.1 e.2
  · exact eligible i 2 e.1 e.2

end Binary

end TetraStereo.Combinatorics.ContactCutResponse

assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.fiber_size
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.Cut.square_bound
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.Cut.density_bound
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.inverse_square
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.Cut.quarter
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.three_count
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.third_half
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.Cut.constant_of_third
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.large_constant
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.three_cuts
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.uniform_affine
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.independent_directions
assert_kernel_only TetraStereo.Combinatorics.ContactCutResponse.independent_cuts
