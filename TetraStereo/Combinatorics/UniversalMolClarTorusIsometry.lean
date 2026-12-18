import TetraStereo.Combinatorics.UniversalMolClarTorusExpansion

/-! # The product code as a physical isometric embedding

Every physical row is either zero or reads off a single coefficient
row multiplied by a known nonzero scalar. Equality of the entire
Z table is therefore precisely equality of coefficient diagonals.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum Inertia
variable {h r t : ℕ} {A : Ens (Label h) r} {B : Ens (Label h) t}
  {x : State h} {s : Label h}

theorem isometry (h : ℕ) : Ortho (code (h := h)) 1 := by
  refine ⟨one_ne_zero,?_⟩
  funext s t
  rw [pull,form_eye,scaled,one_mul,eye]
  by_cases m : s = t
  · subst t
    rw [if_pos rfl]
    simpa only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Complex.ofReal_one] using
      congrArg Complex.ofReal (code_norm s)
  rw [if_neg m]
  exact sum_eq_zero fun x _ => by rw [code_real,code_disjoint m]

def prepare (A : Ens (Label h) r) : Ens (State h) r := encode code A

theorem prepare_column (A : Ens (Label h) r) (j : Fin r) :
    Quantum.ket (prepare A) j = superpose (Quantum.ket A j) :=
  funext fun x => (superpose_apply _ x).symm

theorem prepare_pure (c : Label h → ℂ) : prepare (vector c) = vector (superpose c) :=
  funext fun x => funext fun j => congrFun (prepare_column (vector c) j) x

theorem prepare_inside (A : Ens (Label h) r) : Support.Drawn (inside h) (prepare A) := by
  rw [Support.drawn_iff]
  intro j
  rw [prepare_column]
  exact superpose_inside _

theorem prepare_member (A : Ens (Label h) r) : Support.Drawn (edge h) (prepare A) := by
  rw [Support.drawn_iff]
  intro j
  rw [prepare_column]
  exact superpose_mem _

theorem prepare_singlet (A : Ens (Label h) r) : Support.TotalSinglet (prepare A) :=
  (prepare_member A).singlet

theorem prepare_at (A : Ens (Label h) r) (n : code s x ≠ 0) (j : Fin r) :
    prepare A x j = A s j * code s x :=
  (congrFun (prepare_column A j) x).trans (superpose_at _ n)

theorem prepare_off (A : Ens (Label h) r) (z : ∀ s, code s x = 0) (j : Fin r) :
    prepare A x j = 0 := by
  change Quantum.ket (prepare A) j x = 0
  rw [prepare_column,superpose_apply]
  simp [z]

theorem prepare_entry (A : Ens (Label h) r) {u : Label h} {y : State h}
    (n : code s x ≠ 0) (m : code u y ≠ 0) :
    gram (prepare A) x y = gram A s u * (conj (code s x) * code u y) := by
  rw [gram,gram,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [prepare_at A n,prepare_at A m,map_mul]
  ring

theorem prepare_entry_off (A : Ens (Label h) r) (z : ∀ s, code s x = 0) :
    gram (prepare A) x x = 0 := (Support.row_zero _ _).mpr (prepare_off A z)

theorem prepare_table : SameZ (prepare A) (prepare B) ↔ SameZ A B := by
  constructor
  · intro e s
    have q := e (corner s)
    rw [prepare_entry A (corner_ne s) (corner_ne s),
      prepare_entry B (corner_ne s) (corner_ne s)] at q
    exact mul_right_cancel₀ (mul_ne_zero (by rw [code_real];exact corner_ne s) (corner_ne s)) q
  intro e x
  by_cases t : ∃ s, code s x ≠ 0
  · obtain ⟨s,m⟩ := t
    rw [prepare_entry A m m,prepare_entry B m m,e]
  push Not at t
  rw [prepare_entry_off A t,prepare_entry_off B t]

theorem prepare_faithful : gram (prepare A) = gram (prepare B) ↔ gram A = gram B :=
  faithful (isometry h) _ _

theorem prepare_energy (A : Ens (Label h) r) : energy (prepare A) = energy A := by
  apply Complex.ofReal_injective
  rw [← read_energy,← read_energy,prepare,compress,(isometry h).2,
    show scaled 1 (eye : Obs (Label h)) = eye by funext x y;simp [scaled]]

assert_kernel_only isometry
assert_kernel_only prepare_table
assert_kernel_only prepare_faithful
assert_kernel_only prepare_energy
end
end TetraStereo.Clar.Torus
