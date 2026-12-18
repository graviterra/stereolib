import TetraStereo.Combinatorics.UniversalMolClarFlowsDigits
import Mathlib.Combinatorics.Hall.Finite

/-! # Every balanced word splits into two permutations

Hall's condition follows by counting both endpoints in a subset
of rows. Removing a transversal leaves a second transversal,
including rows whose two endpoints coincide.
-/
namespace TetraStereo.Clar.Flows
open Finset Equiv

variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Fin n × Fin n

def hit (x j : Fin n) : ℕ := if x = j then 1 else 0
def units (x : Fin n × Fin n) (j : Fin n) := hit x.1 j + hit x.2 j
def degree (f : Word n) (j : Fin n) := ∑ i, units (f i) j
def Balanced (f : Word n) := ∀ j, degree f j = 2

theorem degree_total (f : Word n) : (∑ j, degree f j) = 2*n := by
  unfold degree
  rw [sum_comm]
  simp [units,hit,sum_add_distrib,mul_comm]

theorem degree_weight (f : Word n) (w : Fin n → ℕ) :
    (∑ j, degree f j * w j) = ∑ i, fee w (f i) := by
  simp only [degree,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [units,fee,hit,add_mul,sum_add_distrib]

theorem balanced_of_cost {f : Word n}
    (c : ((List.finRange n).map (fee baseThree ∘ f)).sum = target (baseThree (n := n))) : Balanced f := by
  apply no_carries (q := 2) (by decide) (degree f) _ (degree_total f).le
  change (∑ j, degree f j * baseThree j) = 2 * ∑ j : Fin n, baseThree j
  rw [degree_weight]
  rw [target,fin_sum,fin_sum] at c
  exact c

def ends (f : Word n) (i : Fin n) : Finset (Fin n) := {(f i).1,(f i).2}

theorem hall {f : Word n} (h : Balanced f) (s : Finset (Fin n)) :
    s.card ≤ (s.biUnion (ends f)).card := by
  let t := s.biUnion (ends f)
  have row (i : Fin n) (hi : i ∈ s) : ∑ j ∈ t, units (f i) j = 2 := by
    have a : (f i).1 ∈ t := mem_biUnion.mpr ⟨i,hi,by simp [ends]⟩
    have b : (f i).2 ∈ t := mem_biUnion.mpr ⟨i,hi,by simp [ends]⟩
    simp [units,hit,sum_add_distrib,a,b]
  have le : s.card * 2 ≤ t.card * 2 := calc
    _ = ∑ i ∈ s, ∑ j ∈ t, units (f i) j := by
      rw [sum_congr rfl row];simp
    _ = ∑ j ∈ t, ∑ i ∈ s, units (f i) j := sum_comm
    _ ≤ ∑ j ∈ t, degree f j := by
      apply sum_le_sum
      exact fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = _ := by simp [h _]
  change s.card ≤ t.card
  omega

def rest (f : Word n) (P : Perm (Fin n)) (i : Fin n) :=
  if P i = (f i).1 then (f i).2 else (f i).1

theorem split {f : Word n} {P : Perm (Fin n)} (ok : ∀ i, P i ∈ ends f i) (i : Fin n) :
    (P i = (f i).1 ∧ rest f P i = (f i).2) ∨ (P i = (f i).2 ∧ rest f P i = (f i).1) := by
  by_cases e : P i = (f i).1
  · exact .inl ⟨e,if_pos e⟩
  have g := ok i
  simp [ends,e] at g
  exact .inr ⟨g,if_neg e⟩

theorem rest_surjective {f : Word n} (h : Balanced f) {P : Perm (Fin n)}
    (ok : ∀ i, P i ∈ ends f i) : Function.Surjective (rest f P) := by
  intro j
  by_contra! no
  have e (i : Fin n) : units (f i) j = hit (P i) j := by
    have z : hit (rest f P i) j = 0 := if_neg (no i)
    rw [units]
    rcases split ok i with ⟨a,b⟩|⟨a,b⟩
    · rw [← a,← b,z,add_zero]
    rw [← a,← b,z,zero_add]
  have p : ∑ i, hit (P i) j = 1 := (Equiv.sum_comp P (fun i => hit i j)).trans (by simp [hit])
  have g := h j
  simp only [degree,e,p] at g
  contradiction

theorem decompose {f : Word n} (h : Balanced f) :
    ∃ P Q : Perm (Fin n), ∀ i,
      (P i = (f i).1 ∧ Q i = (f i).2) ∨ (P i = (f i).2 ∧ Q i = (f i).1) := by
  obtain ⟨p,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' (ends f)).mp (hall h)
  let P := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
  have g : ∀ i, P i ∈ ends f i := ok
  let Q := Equiv.ofBijective (rest f P) (Finite.surjective_iff_bijective.mp (rest_surjective h g))
  exact ⟨P,Q,split g⟩

assert_kernel_only balanced_of_cost
assert_kernel_only hall
assert_kernel_only decompose
end TetraStereo.Clar.Flows
