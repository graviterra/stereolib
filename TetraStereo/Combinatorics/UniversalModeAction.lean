import TetraStereo.Combinatorics.UniversalModeTrianglesParity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs

/-! # Binary labels modulo arbitrary finite group actions and global complement

The group acts on sites. Count the patterns of each ordered support
over all group elements and both choices of global complement. This
counts stabilizers with multiplicity. Neither freeness nor transitivity
is required. The arity bound depends on the group order.
-/

namespace TetraStereo.Combinatorics.Universal.Mode.Action

open Necklace (opposite opposite_twice toggle erase weight)

variable (G : Type) {I J : Type} [Group G] [Fintype G] [MulAction G I] [Fintype J]

def orbit (s : I → Bool) (z : G × Bool) : I → Bool := fun i => s (z.1 • i) ^^ z.2

def bin (s : I → Bool) (r : J → I) (x : J → Bool) : ℕ :=
  ∑ z : G × Bool, if orbit G s z ∘ r = x then 1 else 0

def Equivalent (s t : I → Bool) := ∃ z : G × Bool, orbit G s z = t

def SmallTests (s t : I → Bool) : Prop :=
  ∀ {K : Type} [Fintype K] (r : K → I), Function.Injective r →
    Even (Fintype.card K) → 2 ^ Fintype.card K ≤ 4 * Fintype.card G →
    bin G s r (fun _ => false) = bin G t r (fun _ => false)

theorem bin_sum [DecidableEq J] (s : I → Bool) (r : J → I) :
    ∑ x, bin G s r x = 2 * Fintype.card G := by
  unfold bin
  rw [Finset.sum_comm]
  simp [Fintype.card_prod,mul_comm]

private def change (b : Bool) : Bool ≃ Bool :=
  ⟨(b ^^ ·),(b ^^ ·),by intro x; cases b <;> cases x <;> rfl,
    by intro x; cases b <;> cases x <;> rfl⟩

theorem bin_opposite (s : I → Bool) (r : J → I) (x : J → Bool) :
    bin G s r (opposite x) = bin G s r x := by
  let e := Equiv.prodCongr (Equiv.refl G) (change true)
  have f (z : G × Bool) : orbit G s (e z) ∘ r = opposite (orbit G s z ∘ r) := by
    funext j
    change (s (z.1 • r j) ^^ (true ^^ z.2)) = !(s (z.1 • r j) ^^ z.2)
    cases s (z.1 • r j) <;> cases z.2 <;> rfl
  have flip (v : J → Bool) : v = opposite x ↔ opposite v = x := by
    constructor
    · rintro rfl; exact opposite_twice x
    rintro rfl; exact (opposite_twice v).symm
  unfold bin
  rw [← Equiv.sum_comp e (fun z => if orbit G s z ∘ r = x then 1 else 0)]
  simp only [f,flip]

private theorem erase_cell [DecidableEq J] (j : J) (u x : J → Bool) :
    (if erase j u = erase j x then 1 else 0) =
    (if u = x then 1 else 0) + (if u = toggle j x then 1 else 0) := by
  have cond (v : J → Bool) : u = v ↔ erase j u = erase j v ∧ u j = v j := by
    refine ⟨by rintro rfl; exact ⟨rfl,rfl⟩,fun h => ?_⟩
    funext i
    by_cases g : i = j
    · rw [g,h.2]
    exact congrFun h.1 ⟨i,g⟩
  have e : erase j (toggle j x) = erase j x := by
    funext k
    simp [erase,toggle,k.property]
  simp only [cond x,cond (toggle j x),e]
  by_cases h : erase j u = erase j x
  · simp only [h,↓reduceIte,true_and,toggle]
    cases u j <;> cases x j <;> rfl
  simp [h]

theorem bin_erase [DecidableEq J] (s : I → Bool) (r : J → I) (j : J) (x : J → Bool) :
    bin G s (erase j r) (erase j x) = bin G s r x + bin G s r (toggle j x) := by
  unfold bin
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => erase_cell j (orbit G s z ∘ r) x

def AgreeBelow [DecidableEq J] (s t : I → Bool) (r : J → I) : Prop :=
  ∀ (j : J) (u : {k // k ≠ j} → Bool), bin G s (erase j r) u = bin G t (erase j r) u

def delta (s t : I → Bool) (r : J → I) (x : J → Bool) : ℤ :=
  (bin G s r x : ℤ) - bin G t r x

variable {G} {s t : I → Bool} {r : J → I}

theorem AgreeBelow.parity [DecidableEq J] (h : AgreeBelow G s t r) (x : J → Bool) :
    delta G s t r x = (-1 : ℤ) ^ weight x * delta G s t r (fun _ => false) := by
  let D := delta G s t r
  have flip (j : J) (u : J → Bool) : D (toggle j u) = -D u := by
    have e := h j (erase j u)
    rw [bin_erase,bin_erase] at e
    unfold D delta
    omega
  let mask (S : Finset J) := fun j => decide (j ∈ S)
  have alt (S : Finset J) : D (mask S) = (-1 : ℤ)^S.card * D (fun _ => false) := by
    induction S using Finset.induction with
    | empty => simp [mask]
    | @insert j S h ih =>
      have g : mask (insert j S) = toggle j (mask S) := by
        funext k
        by_cases a : k = j <;> simp [mask,toggle,a,h]
      rw [g,flip,ih,Finset.card_insert_of_notMem h,pow_succ]
      simp
  have eq : mask (Finset.univ.filter fun j => x j) = x := by funext j; simp [mask]
  have g := alt (Finset.univ.filter fun j => x j)
  rw [eq] at g
  exact g

theorem AgreeBelow.bound [DecidableEq J] (h : AgreeBelow G s t r)
    (ne : bin G s r (fun _ => false) ≠ bin G t r (fun _ => false)) :
    Even (Fintype.card J) ∧ 2 ^ Fintype.card J ≤ 4 * Fintype.card G := by
  constructor
  · by_contra e
    have g := h.parity (opposite (fun _ => false))
    have w : weight (opposite (fun _ : J => false)) = Fintype.card J := by simp [weight,opposite]
    rw [w,(Nat.not_even_iff_odd.mp e).neg_one_pow,neg_one_mul] at g
    simp only [delta,bin_opposite] at g
    omega
  have lower (x : J → Bool) : 1 ≤ bin G s r x + bin G t r x := by
    have g := h.parity x
    rw [neg_one_pow_eq_ite] at g
    split at g <;> simp only [one_mul,neg_one_mul,delta] at g <;> omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => lower x)
  rw [Finset.sum_add_distrib,bin_sum,bin_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_bool,smul_eq_mul,mul_one] at total
  omega

theorem SmallTests.all (h : SmallTests G s t) (r : J → I) (inj : Function.Injective r) :
    ∀ x, bin G s r x = bin G t r x := by
  classical
  suffices aux : ∀ n : ℕ, ∀ {K : Type} [Fintype K] (a : K → I), Fintype.card K < n →
      Function.Injective a → ∀ x, bin G s a x = bin G t a x from
    aux (Fintype.card J + 1) r (Nat.lt_succ_self _) inj
  intro n
  induction n with
  | zero => intro K _ a hn; omega
  | succ n ih =>
    intro K _ a hn ha x
    have low : AgreeBelow G s t a := by
      intro j
      have size : Fintype.card {k // k ≠ j} < Fintype.card K :=
        Fintype.card_subtype_lt (x := j) (by simp)
      exact ih (erase j a) (by omega) (ha.comp Subtype.val_injective)
    have e : bin G s a (fun _ => false) = bin G t a (fun _ => false) := by
      by_contra ne
      exact ne (h a ha (low.bound ne).1 (low.bound ne).2)
    have g := low.parity x
    simp only [delta,e,sub_self,mul_zero] at g
    omega

theorem Equivalent.all (h : Equivalent G s t) (r : J → I) (x : J → Bool) :
    bin G s r x = bin G t r x := by
  obtain ⟨⟨g,b⟩,rfl⟩ := h
  let e := Equiv.prodCongr (Equiv.mulLeft g) (change b)
  have act (z : G × Bool) : orbit G (orbit G s (g,b)) z = orbit G s (e z) := by
    funext i
    change ((s (g • z.1 • i) ^^ b) ^^ z.2) = (s ((g*z.1) • i) ^^ (b ^^ z.2))
    rw [mul_smul,Bool.xor_assoc]
  unfold bin
  simp only [act]
  exact (Equiv.sum_comp e (fun z => if orbit G s z ∘ r = x then 1 else 0)).symm

theorem equivalent_iff_small [Fintype I] : Equivalent G s t ↔ SmallTests G s t := by
  refine ⟨fun h _ _ a _ _ _ => h.all a _,fun h => ?_⟩
  have g := h.all id Function.injective_id t
  have positive : 1 ≤ bin G t id t := by
    unfold bin
    have self : orbit G t (1,false) ∘ id = t := by funext i; simp [orbit]
    have lo := Finset.single_le_sum (s := Finset.univ)
      (f := fun z => if orbit G t z ∘ id = t then 1 else 0)
      (fun z _ => Nat.zero_le _) (Finset.mem_univ (1,false))
    simpa only [self,↓reduceIte] using lo
  by_contra no
  have ne (z : G × Bool) : orbit G s z ∘ id ≠ t := fun e => no ⟨z,e⟩
  have zero : bin G s id t = 0 := by simp only [bin,ne,↓reduceIte,Finset.sum_const_zero]
  omega

assert_kernel_only bin_sum
assert_kernel_only bin_opposite
assert_kernel_only bin_erase
assert_kernel_only AgreeBelow.parity
assert_kernel_only AgreeBelow.bound
assert_kernel_only SmallTests.all
assert_kernel_only Equivalent.all
assert_kernel_only equivalent_iff_small
end TetraStereo.Combinatorics.Universal.Mode.Action
