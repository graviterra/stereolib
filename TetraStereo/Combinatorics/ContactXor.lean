import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TetraStereo.KernelOnly

/-! # Signed equations for binary parity rows

Each site has a pair of signs. Their half-difference D and half-sum U
occupy complementary supports. Fix D to be the indicator of the word.
The remaining U signs can be balanced separately on disjoint private
sets even when the same sites also occur as endpoints in other rows.
-/

namespace TetraStereo.Combinatorics.ContactXor

open Finset

variable {I J : Type*}

def Sign (z : ℤ) : Prop := z = 1 ∨ z = -1

def Pair (e : Bool) (d u : ℤ) : Prop :=
  if e then Sign d ∧ u = 0 else d = 0 ∧ Sign u

def D (s t : I → ℤ) (i : I) := (s i - t i) / 2

def U (s t : I → ℤ) (i : I) := (s i + t i) / 2

def Encodes (e : I → Bool) (s t : I → ℤ) : Prop :=
  ∀ i, Sign (s i) ∧ Sign (t i) ∧ (e i = true ↔ s i ≠ t i)

def bit (e : I → Bool) (i : I) : ℤ := if e i then 1 else 0

theorem pair_of_signs {e : I → Bool} {s t : I → ℤ} (h : Encodes e s t) (i : I) :
    Pair (e i) (D s t i) (U s t i) := by
  obtain ⟨hs,ht,he⟩ := h i
  cases hi : e i <;> simp [D, U, Pair, Sign, hi] at hs ht he ⊢ <;> omega

private theorem bit_pair (e : I → Bool) {i : I} {u : ℤ} (h : Pair (e i) (bit e i) u) :
    Sign (bit e i + u) ∧ Sign (u - bit e i) ∧
    (e i = true ↔ bit e i + u ≠ u - bit e i) := by
  cases hi : e i <;> simp [Pair, Sign, bit, hi] at h ⊢ <;> omega

structure Row (I : Type*) where
  F : Finset I
  a : Option I
  b : Option I

/-- A missing endpoint has permanent value zero. -/
def atEnd (d : I → ℤ) : Option I → ℤ
  | none => 0
  | some i => d i

def rhs (r : Row I) (d : I → ℤ) (g : ℤ) :=
  if (r.F.card : ℤ) % 2 = 0 then atEnd d r.a - atEnd d r.b
  else atEnd d r.a + atEnd d r.b - g

def Valid (r : Row I) (e : I → Bool) : Prop :=
  (∑ i ∈ r.F, bit e i) % 2 = (atEnd (bit e) r.a + atEnd (bit e) r.b) % 2

def Equation (r : Row I) (d u : I → ℤ) (g : ℤ) : Prop :=
  ∑ i ∈ r.F, u i = rhs r d g

private theorem endpoint_parity {e : I → Bool} {d u : I → ℤ}
    (hu : ∀ i, Pair (e i) (d i) (u i)) (a : Option I) :
    atEnd d a % 2 = atEnd (bit e) a := by
  cases a with
  | none => rfl
  | some i =>
    have h := hu i
    cases hi : e i <;> simp [Pair, Sign, atEnd, bit, hi] at h ⊢ <;> omega

private theorem private_parity {e : I → Bool} {d u : I → ℤ}
    (hu : ∀ i, Pair (e i) (d i) (u i)) (F : Finset I) :
    (∑ i ∈ F, u i) % 2 = ((F.card : ℤ) - ∑ i ∈ F, bit e i) % 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have h := hu i
    have p : u i % 2 = (1 - bit e i) % 2 := by
      cases he : e i <;> simp [Pair, Sign, bit, he] at h ⊢ <;> omega
    omega

/-- Reduction modulo two works for arbitrary signs, including either anchor. -/
theorem row_sound (r : Row I) {e : I → Bool} {d u : I → ℤ} {g : ℤ}
    (hu : ∀ i, Pair (e i) (d i) (u i)) (hg : Sign g) (eq : Equation r d u g) :
    Valid r e := by
  have a := endpoint_parity hu r.a
  have b := endpoint_parity hu r.b
  have f := private_parity hu r.F
  unfold Sign at hg
  unfold Valid
  unfold Equation rhs at eq
  split at eq <;> omega

/-- At each available site choose a sign that leaves a target in [-1,1].
Parity forces the residual target to vanish when the set is empty. -/
private theorem balance (e : I → Bool) (F : Finset I) (z : ℤ)
    (low : -1 ≤ z) (high : z ≤ 1)
    (par : z % 2 = ((F.card : ℤ) - ∑ i ∈ F, bit e i) % 2) :
    ∃ u : I → ℤ, (∀ i ∈ F, Pair (e i) (bit e i) (u i)) ∧ (∑ i ∈ F, u i) = z := by
  classical
  induction F using Finset.induction_on generalizing z with
  | empty =>
    simp at par
    exact ⟨fun _ => 0, by simp, by rw [sum_empty]; omega⟩
  | @insert i F hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at par
    let a : ℤ := if e i then 0 else if z = 0 then 1 else z
    have ok : Pair (e i) (bit e i) a ∧ -1 ≤ z - a ∧ z - a ≤ 1 ∧
        a % 2 = (1 - bit e i) % 2 := by
      cases he : e i <;> by_cases hz : z = 0 <;>
        simp [a, Pair, Sign, bit, he, hz] <;> omega
    obtain ⟨u,hu,su⟩ := ih (z - a) ok.2.1 ok.2.2.1 (by omega)
    let v := fun j => if j = i then a else u j
    have same (j) (hj : j ∈ F) : v j = u j := if_neg (ne_of_mem_of_not_mem hj hi)
    refine ⟨v, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa only [v, if_true] using ok.1
      · rw [same j hj]
        exact hu j hj
    · rw [sum_insert hi, sum_congr rfl same, su, show v i = a from if_pos rfl]
      omega

private theorem endpoint_bit (e : I → Bool) (a : Option I) :
    0 ≤ atEnd (bit e) a ∧ atEnd (bit e) a ≤ 1 := by
  cases a with
  | none => simp [atEnd]
  | some i => cases h : e i <;> simp [atEnd, bit, h]

theorem row_complete (r : Row I) {e : I → Bool} (ok : Valid r e) :
    ∃ u : I → ℤ, (∀ i ∈ r.F, Pair (e i) (bit e i) (u i)) ∧ Equation r (bit e) u 1 := by
  have a := endpoint_bit e r.a
  have b := endpoint_bit e r.b
  unfold Valid at ok
  apply balance
  all_goals unfold rhs; split <;> omega

/-- All private sets are disjoint. Endpoints are unrestricted and may be
reused in any number of equations. Every site outside the private sets
has first sign +1 in the construction. -/
theorem assemble (r : J → Row I)
    (apart : ∀ j k, j ≠ k → Disjoint (r j).F (r k).F)
    {e : I → Bool} (ok : ∀ j, Valid (r j) e) :
    ∃ s t : I → ℤ, Encodes e s t ∧ (∀ j, Equation (r j) (D s t) (U s t) 1) ∧
      ∀ i, (∀ j, i ∉ (r j).F) → s i = 1 := by
  classical
  choose u hu eq using fun j => row_complete (r j) (ok j)
  let v := fun i => if h : ∃ j, i ∈ (r j).F then u h.choose i else 1 - bit e i
  have same (j) (i) (hi : i ∈ (r j).F) : v i = u j i := by
    have h : ∃ k, i ∈ (r k).F := ⟨j,hi⟩
    have unique : h.choose = j := by
      by_contra ne
      exact disjoint_left.mp (apart _ _ ne) h.choose_spec hi
    simp only [v, dif_pos h, unique]
  have pairs (i) : Pair (e i) (bit e i) (v i) := by
    by_cases h : ∃ j, i ∈ (r j).F
    · rw [same h.choose i h.choose_spec]
      exact hu _ _ h.choose_spec
    · simp only [v, dif_neg h]
      cases he : e i <;> simp [Pair, bit, he, Sign]
  let s := fun i => bit e i + v i
  let t := fun i => v i - bit e i
  have hd : D s t = bit e := by funext i; unfold D s t; omega
  have hv : U s t = v := by funext i; unfold U s t; omega
  refine ⟨s,t,fun i => bit_pair e (pairs i),?_,?_⟩
  · intro j
    rw [hd,hv,Equation,sum_congr rfl (same j)]
    exact eq j
  · intro i hi
    have h : ¬ ∃ j, i ∈ (r j).F := fun ⟨j,h⟩ => hi j h
    simp only [s,v,dif_neg h]
    omega

/-- With a separate common sign no spare site is needed. -/
theorem common_iff (r : J → Row I)
    (apart : ∀ j k, j ≠ k → Disjoint (r j).F (r k).F) (e : I → Bool) :
    (∀ j, Valid (r j) e) ↔
      ∃ (s t : I → ℤ) (g : ℤ), Encodes e s t ∧ Sign g ∧
        ∀ j, Equation (r j) (D s t) (U s t) g := by
  constructor
  · intro ok
    obtain ⟨s,t,enc,eq,_⟩ := assemble r apart ok
    exact ⟨s,t,1,enc,Or.inl rfl,eq⟩
  · rintro ⟨s,t,g,enc,hg,eq⟩ j
    exact row_sound _ (pair_of_signs enc) hg (eq j)

/-- Obtain the shared sign from any designated nonprivate site. -/
theorem anchored_iff (r : J → Row I)
    (apart : ∀ j k, j ≠ k → Disjoint (r j).F (r k).F)
    (k : I) (free : ∀ j, k ∉ (r j).F) (e : I → Bool) :
    (∀ j, Valid (r j) e) ↔
      ∃ s t : I → ℤ, Encodes e s t ∧ ∀ j, Equation (r j) (D s t) (U s t) (s k) := by
  constructor
  · intro ok
    obtain ⟨s,t,enc,eq,h⟩ := assemble r apart ok
    exact ⟨s,t,enc,by rw [h k free]; exact eq⟩
  · rintro ⟨s,t,enc,eq⟩ j
    exact row_sound _ (pair_of_signs enc) (enc k).1 (eq j)

/-- Independent rows over any field have distinct representatives in
their supports. For each subfamily restrict the vectors to the union
of their supports, giving Hall's inequality by dimension. -/
theorem representatives [Finite J] {K : Type*} [Field K] (v : J → I → K)
    (ind : LinearIndependent K v) (A : J → Finset I)
    (support : ∀ j i, i ∉ A j → v j i = 0) :
    ∃ p : J → I, Function.Injective p ∧ ∀ j, p j ∈ A j := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro S
  let B := S.biUnion A
  let w := fun j : S => fun i : B => v j.val i.val
  have hw : LinearIndependent K w := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h
    have hs : LinearIndependent K (fun j : S => v j.val) := ind.comp _ Subtype.val_injective
    apply (Fintype.linearIndependent_iff.mp hs) g
    funext i
    by_cases hi : i ∈ B
    · have val := congrFun h ⟨i,hi⟩
      simpa only [w, sum_apply, Pi.smul_apply, Pi.zero_apply] using val
    · rw [sum_apply, Pi.zero_apply]
      refine sum_eq_zero fun j _ => ?_
      have out : i ∉ A j.val := fun he => hi (mem_biUnion.mpr ⟨_,j.property,he⟩)
      rw [Pi.smul_apply, support _ _ out, smul_zero]
  simpa only [Module.finrank_pi, Fintype.card_coe] using hw.fintype_card_le_finrank

private theorem endpoints (A : Finset I) (small : A.card ≤ 2) :
    ∃ a b : Option I, ∀ d : I → ℤ, (∑ i ∈ A, d i) = atEnd d a + atEnd d b := by
  classical
  by_cases two : A.card = 2
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
    exact ⟨some a, some b, fun d => by simp [atEnd, ab]⟩
  by_cases one : A.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp one
    exact ⟨some a, none, fun d => by simp [atEnd]⟩
  have empty := card_eq_zero.mp (show A.card = 0 by omega)
  exact ⟨none, none, fun d => by simp [atEnd, empty]⟩

/-- Independent parity checks of weight at most three compile with a
single private site per row. Strictly fewer checks than sites guarantee
an on-site anchor. The row design and anchor are fixed before the word. -/
theorem sparse_checks [Fintype I] [Fintype J] {K : Type*} [Field K] (v : J → I → K)
    (ind : LinearIndependent K v) (A : J → Finset I)
    (support : ∀ j i, i ∉ A j → v j i = 0) (small : ∀ j, (A j).card ≤ 3)
    (room : Fintype.card J < Fintype.card I) :
    ∃ (r : J → Row I) (k : I), (∀ j, (r j).F.card = 1) ∧
      ∀ e : I → Bool, (∀ j, (∑ i ∈ A j, bit e i) % 2 = 0) ↔
        ∃ s t : I → ℤ, Encodes e s t ∧ ∀ j, Equation (r j) (D s t) (U s t) (s k) := by
  classical
  obtain ⟨p,inj,hp⟩ := representatives v ind A support
  have few (j) : ((A j).erase (p j)).card ≤ 2 := by
    rw [card_erase_of_mem (hp j)]
    have := small j
    omega
  choose a b hab using fun j => endpoints _ (few j)
  let r := fun j => Row.mk {p j} (a j) (b j)
  have apart : ∀ j k, j ≠ k → Disjoint (r j).F (r k).F := by
    intro j k ne
    exact disjoint_singleton_left.mpr (fun h => ne (inj (mem_singleton.mp h)))
  have ns : ¬ Function.Surjective p := fun sur =>
    room.not_ge (Fintype.card_le_of_surjective p sur)
  obtain ⟨k,hk⟩ := not_forall.mp ns
  have free (j) : k ∉ (r j).F := fun h => hk ⟨j,(mem_singleton.mp h).symm⟩
  refine ⟨r,k,fun _ => card_singleton _,fun e => ?_⟩
  rw [← anchored_iff r apart k free e]
  apply forall_congr'
  intro j
  have eq := sum_erase_add (A j) (bit e) (hp j)
  rw [hab j] at eq
  simp only [Valid, r, sum_singleton]
  omega

assert_kernel_only TetraStereo.Combinatorics.ContactXor.pair_of_signs
assert_kernel_only TetraStereo.Combinatorics.ContactXor.row_sound
assert_kernel_only TetraStereo.Combinatorics.ContactXor.row_complete
assert_kernel_only TetraStereo.Combinatorics.ContactXor.assemble
assert_kernel_only TetraStereo.Combinatorics.ContactXor.anchored_iff
assert_kernel_only TetraStereo.Combinatorics.ContactXor.representatives
assert_kernel_only TetraStereo.Combinatorics.ContactXor.sparse_checks
assert_kernel_only TetraStereo.Combinatorics.ContactXor.common_iff

end TetraStereo.Combinatorics.ContactXor
