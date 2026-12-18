import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredBoth

/-! # Unnormalized event and expected cost for the remaining measurement tree -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {K : Type*} {p q r t δ : ℝ} {n d : ℕ} {P Q R : K → ℝ} {A B : K → Result}
  {x y : Result}

def bill (E : Finset K) (d : ℕ) (p : ℝ) (A : K → Result) : Result :=
  ⟨∑ z ∈ E, (A z).accept,(d:ℝ)*p + ∑ z ∈ E, (A z).copies⟩

structure Bounded (n : ℕ) (p : ℝ) (x : Result) : Prop where
  lower : 0 ≤ x.accept
  upper : x.accept ≤ p
  paid : 0 ≤ x.copies
  budget : x.copies ≤ (n:ℝ)*p

def agreement (p q : ℝ) (x y : Result) :=
  geom x.accept y.accept + geom (p-x.accept) (q-y.accept)

structure Ledger (δ : ℝ) (n : ℕ) (p q r : ℝ) (x y : Result) : Prop where
  left : Bounded n p x
  right : Bounded n q y
  cap : (1-δ)^n*r ≤ agreement p q x y
  both : r ≤ agreement p q x y + δ*geom x.copies y.copies
  first : Side δ p q r x.accept y.accept x.copies
  second : Side δ q p r (q-y.accept) (p-x.accept) y.copies

theorem bill_bounded (E : Finset K) (d : ℕ) (hp : 0 ≤ p) (s : ∑ z ∈ E, P z = p)
    (h : ∀ z ∈ E, Bounded n (P z) (A z)) : Bounded (d+n) p (bill E d p A) := by
  refine ⟨sum_nonneg (fun z hz => (h _ hz).lower),
    (sum_le_sum (fun z hz => (h _ hz).upper)).trans_eq s,
    add_nonneg (mul_nonneg (Nat.cast_nonneg d) hp) (sum_nonneg fun z hz => (h _ hz).paid),?_⟩
  have t := sum_le_sum fun z hz => (h z hz).budget
  rw [←mul_sum,s] at t
  rw [Nat.cast_add,add_mul]
  exact add_le_add le_rfl t

theorem bill_agreement (E : Finset K) (d : ℕ)
    (s : ∑ z ∈ E, P z = p) (t : ∑ z ∈ E, Q z = q)
    (a : ∀ z ∈ E, Bounded n (P z) (A z)) (b : ∀ z ∈ E, Bounded n (Q z) (B z)) :
    (∑ z ∈ E, agreement (P z) (Q z) (A z) (B z)) ≤
      agreement p q (bill E d p A) (bill E d q B) := by
  have u := sum_geom E (fun z hz => sub_nonneg.mpr (a z hz).upper)
    (fun z hz => sub_nonneg.mpr (b z hz).upper)
  rw [sum_sub_distrib,sum_sub_distrib,s,t] at u
  rw [show (∑ z ∈ E, agreement (P z) (Q z) (A z) (B z)) = _ from sum_add_distrib]
  exact add_le_add (sum_geom E (fun z hz => (a z hz).lower) (fun z hz => (b z hz).lower)) u

assert_kernel_only bill_bounded
assert_kernel_only bill_agreement

end Stored

end
end TetraStereo.Clar.Hidden
