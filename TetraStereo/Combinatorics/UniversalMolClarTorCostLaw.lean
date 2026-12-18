import TetraStereo.Combinatorics.UniversalMolClarTorCostMarginals

/-! # Finite diagonal laws and local real-valued tests

A test may be any function of at most four specified spins.
Zero mass of a local event excludes that event pointwise.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i : ℕ}
abbrev Law (V : Type*) := Spin V → ℝ

def law (A : Ens (Spin V) i) : Law V := fun x => ∑ a, Complex.normSq (A x a)
def mean (p G : Law V) := ∑ x, p x * G x
def reads (S : Finset V) (G : Law V) :=
  ∀ x y, (∀ a ∈ S, x a = y a) → G x = G y

def TestsOn (U : Finset V) (p q : Law V) :=
  ∀ S ⊆ U, S.card ≤ 4 → ∀ G, reads S G → mean p G = mean q G

def Absent (p : Law V) (F : Spin V → Prop) :=
  ∀ x, F x → p x = 0

omit [Fintype V] [DecidableEq V] in
theorem law_nonneg (A : Ens (Spin V) i) (x) : 0 ≤ law A x :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype V] [DecidableEq V] in
theorem law_eq_zero (A : Ens (Spin V) i) (x) :
    law A x = 0 ↔ ∀ a, A x a = 0 := by
  rw [← Support.row_zero,Support.row_mass,Complex.ofReal_eq_zero]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem gram_nonzero (A : Ens (Spin V) i) (x) :
    gram A x x ≠ 0 ↔ law A x ≠ 0 := by
  rw [Support.row_mass,Ne,Complex.ofReal_eq_zero]
  rfl

theorem mean_sub (p G H : Law V) :
    mean p (fun x => G x - H x) = mean p G - mean p H :=
  by simp [mean,mul_sub,sum_sub_distrib]

theorem mean_add (p G H : Law V) :
    mean p (fun x => G x + H x) = mean p G + mean p H :=
  by simp [mean,mul_add,sum_add_distrib]

theorem mean_rescale (p G : Law V) (t : ℝ) :
    mean p (fun x => t * G x) = t * mean p G := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def indicator (P : Spin V → Prop) : Law V := fun x => if P x then 1 else 0

theorem absent_iff {p : Law V} {F : Spin V → Prop} (a : ∀ x, 0 ≤ p x) :
    mean p (indicator F) = 0 ↔ Absent p F := by
  have g (x) (_ : x ∈ univ) : 0 ≤ p x * indicator F x := by
    unfold indicator
    split <;> simp [a]
  rw [mean,sum_eq_zero_iff_of_nonneg g]
  exact forall_congr' fun x => by by_cases e : F x <;> simp [indicator,e]

theorem TestsOn.excludes {U S : Finset V} {p q : Law V} {F : Spin V → Prop}
    (d : TestsOn U p q) (a : ∀ x, 0 ≤ p x) (b : ∀ x, 0 ≤ q x)
    (u : S ⊆ U) (l : S.card ≤ 4)
    (r : ∀ x y, (∀ k ∈ S, x k = y k) → (F x ↔ F y))
    (p0 : Absent p F) : Absent q F := by
  apply (absent_iff b).mp
  have g : reads S (indicator F) := fun x y e => by simp only [indicator,r x y e]
  rw [← d S u l _ g]
  exact (absent_iff a).mpr p0

assert_kernel_only TestsOn.excludes
end
end TetraStereo.Clar.TorCost.Locality
