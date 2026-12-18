import TetraStereo.Combinatorics.UniversalMolClarSixPureAggregate

/-! # Relative phase links in an arbitrary family

Two nonzero rows are linked when their Hermitian pairing is the
same throughout the family. With the squared lengths prescribed,
links are transitive and a fixed real pairing leaves at most two
choices. This applies to complex targets and their pure competitors.
-/
namespace TetraStereo.Clar.Six.Phases
open Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {H : Type*} {a f g : H → ℂ} {F T : Set (H → ℂ)} {p q t : H}

def edge (f : H → ℂ) (p q : H) := f p * conj (f q)

def Lengths (a : H → ℂ) (F : Set (H → ℂ)) :=
  ∀ f ∈ F, ∀ p, Complex.normSq (f p) = Complex.normSq (a p)

def Linked (F : Set (H → ℂ)) (p q : H) :=
  ∀ f ∈ F, ∀ g ∈ F, edge f p q = edge g p q

def Two (F : Set (H → ℂ)) (p q : H) :=
  ∃ z w, ∀ f ∈ F, edge f p q = z ∨ edge f p q = w

def Splits (F : Set (H → ℂ)) :=
  (∀ p q, Linked F p q) ∨ ∃ p q, ¬Linked F p q ∧ Two F p q

theorem edge_swap (f : H → ℂ) (p q : H) : edge f q p = conj (edge f p q) := by
  simp [edge,mul_comm]

theorem Linked.swap (e : Linked F p q) : Linked F q p :=
  fun f x g y => by rw [edge_swap,edge_swap g,e _ x _ y]

theorem Two.swap (e : Two F p q) : Two F q p := by
  obtain ⟨z,w,h⟩ := e
  refine ⟨conj z,conj w,fun f x => ?_⟩
  rw [edge_swap]
  exact (h f x).imp (congrArg conj) (congrArg conj)

theorem Linked.sub (e : Linked F p q) (s : T ⊆ F) : Linked T p q :=
  fun f x g y => e f (s x) g (s y)

theorem Lengths.sub (l : Lengths a F) (s : T ⊆ F) : Lengths a T := fun f x => l f (s x)

theorem Lengths.zero (l : Lengths a F) (x : f ∈ F) : f p = 0 ↔ a p = 0 := by
  rw [←Complex.normSq_eq_zero,l _ x,Complex.normSq_eq_zero]

theorem Lengths.ne (l : Lengths a F) (n : ¬ Linked F p q) : a p ≠ 0 := by
  intro z
  apply n
  intro f x g y
  rw [edge,edge,(l.zero x).mpr z,(l.zero y).mpr z,zero_mul,zero_mul]

theorem Lengths.self (l : Lengths a F) (p : H) : Linked F p p := by
  intro f x g y
  simpa only [Complex.normSq_eq_conj_mul_self,edge,mul_comm] using
    congrArg Complex.ofReal ((l f x p).trans (l g y p).symm)

theorem Lengths.join (l : Lengths a F) (n : a t ≠ 0)
    (u : Linked F p t) (v : Linked F t q) : Linked F p q := by
  have e (f) : edge f p q * edge f t t = edge f p t * edge f t q := by
    simp only [edge]
    ring
  intro f x g y
  have k := mt (l.zero (p := t) x).mp n
  apply mul_right_cancel₀ (show edge f t t ≠ 0 from mul_ne_zero k (by simp [k]))
  rw [e,(l.self t) f x g y,e,u f x g y,v f x g y]

theorem dot_fixed (x : Complex.normSq (f p) = Complex.normSq (g p))
    (y : Complex.normSq (f q) = Complex.normSq (g q))
    (z : dot (f p) (f q) = dot (g p) (g q)) :
    Complex.normSq (f p + f q) = Complex.normSq (g p + g q) := by
  apply Complex.ofReal_injective
  have r := congrArg Complex.ofReal x
  have s := congrArg Complex.ofReal y
  simp only [Complex.normSq_eq_conj_mul_self,map_add,dot] at r s z ⊢
  linear_combination r + s + z

theorem Lengths.two (l : Lengths a F)
    (w : ∀ f ∈ F, ∀ g ∈ F, dot (f p) (f q) = dot (g p) (g q)) : Two F p q := by
  rcases F.eq_empty_or_nonempty with e|⟨f,x⟩
  · exact ⟨0,0,fun _ h => (e ▸ h : _ ∈ (∅ : Set (H → ℂ))).elim⟩
  refine ⟨edge f p q,conj (edge f p q),fun g y => ?_⟩
  have k (j) := (l f x j).trans (l g y j).symm
  exact Comparison.edge_choice (k p) (k q) (dot_fixed (k p) (k q) (w f x g y))

theorem Lengths.varies (l : Lengths a F) (e : ¬Splits F) (n : ¬Linked F p q) :
    ∃ f ∈ F, ∃ g ∈ F, dot (f p) (f q) ≠ dot (g p) (g q) := by
  by_contra! z
  exact e (.inr ⟨p,q,n,l.two z⟩)

assert_kernel_only Lengths.join
assert_kernel_only Lengths.varies
end
end TetraStereo.Clar.Six.Phases
