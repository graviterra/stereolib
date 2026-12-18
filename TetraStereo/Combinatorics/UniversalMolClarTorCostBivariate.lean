import TetraStereo.Combinatorics.UniversalMolClarTorCostSlices

/-! # Joint spin and off-axis budgets

Two ensembles give the same physically affordable data precisely
when they give the same logical Pauli data at the two costs.
No normalization or rank condition is needed for this identity.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {h i n : ℕ} {s f : ℕ} {r : Bool}

def totalSpins (w : Quantum.Word (Fin h)) := ∑ j, spins (w j)

def totalFlips (w : Quantum.Word (Fin h)) := ∑ j, flips (w j)

def Observes (r : Bool) (s f : ℕ) (A : Ens (Torus.State h) i) (B : Ens (Torus.State h) n) :=
  ∀ w : Pattern h, permitted r w → Quantum.weight w ≤ s → other Z w ≤ f →
    read A (matrix w) = read B (matrix w)

def Knows (r : Bool) (s f : ℕ) (A : Ens (Label h) i) (B : Ens (Label h) n) :=
  ∀ w, permitted r w → totalSpins w ≤ s → totalFlips w ≤ f →
    read A (matrix w) = read B (matrix w)

variable {A : Ens (Label h) i} {B : Ens (Label h) n}

theorem recover (e : Observes r s f (Torus.prepare A) (Torus.prepare B)) :
    Knows r s f A B := by
  intro w g a b
  apply Span.equal (tens_span (pauli ∘ w)
    (P := fun j => Local r (spins (w j)) (flips (w j)))
    (fun j => reach (w j) (fun p => g p j)))
  rintro _ ⟨O,v,rfl⟩
  choose t ht using v
  have p : permitted r (assemble t) := by
    rw [permitted_block,block_assemble]
    exact fun j => (ht j).1
  have q : Quantum.weight (assemble t) ≤ s := by
    rw [weight_sum,block_assemble]
    exact (sum_le_sum (fun j _ => (ht j).2.1)).trans a
  have u : other Z (assemble t) ≤ f := by
    rw [flips_sum,block_assemble]
    exact (sum_le_sum (fun j _ => (ht j).2.2.1)).trans b
  have m := e _ p q u
  have eq : O = fun j => cell (t j) := funext fun j => (ht j).2.2.2
  rw [read_pattern,read_pattern,block_assemble,← eq] at m
  exact m

theorem simulate (e : Knows r s f A B) :
    Observes r s f (Torus.prepare A) (Torus.prepare B) := by
  intro w g a b
  rw [read_pattern,read_pattern]
  rw [permitted_block] at g
  rw [weight_sum] at a
  rw [flips_sum] at b
  apply Span.equal (tens_span (fun j => cell (block w j))
    (P := fun j => Logical r (Quantum.weight (block w j)) (other Z (block w j)))
    (fun j => cheap _ (g j)))
  rintro _ ⟨O,v,rfl⟩
  choose t ht using v
  have p : permitted r t := fun z j => (ht j).1 z
  have q : totalSpins t ≤ s := (sum_le_sum (fun j _ => (ht j).2.1)).trans a
  have u : totalFlips t ≤ f := (sum_le_sum (fun j _ => (ht j).2.2.1)).trans b
  have eq : O = pauli ∘ t := funext fun j => (ht j).2.2.2
  rw [eq]
  exact e _ p q u

theorem bivariate (r : Bool) (s f : ℕ) (A : Ens (Label h) i) (B : Ens (Label h) n) :
    Observes r s f (Torus.prepare A) (Torus.prepare B) ↔ Knows r s f A B :=
  ⟨recover,simulate⟩

theorem all_spins (w : Pattern h) : Quantum.weight w ≤ 50*h :=
  (card_le_univ _).trans_eq (Torus.sites h)

theorem all_flips (w : Pattern h) : other Z w ≤ 50*h :=
  (card_le_univ _).trans_eq (Torus.sites h)

theorem total_spins_le (w : Quantum.Word (Fin h)) : totalSpins w ≤ 4*h := by
  have a (j) : spins (w j) ≤ 4 := by cases w j <;> decide
  exact (sum_le_sum (fun j _ => a j)).trans_eq (by simp [mul_comm])

theorem total_flips_le (w : Quantum.Word (Fin h)) : totalFlips w ≤ 2*h := by
  have a (j) : flips (w j) ≤ 2 := by cases w j <;> decide
  exact (sum_le_sum (fun j _ => a j)).trans_eq (by simp [mul_comm])

assert_kernel_only bivariate
assert_kernel_only total_spins_le
assert_kernel_only total_flips_le
end
end TetraStereo.Clar.TorCost
