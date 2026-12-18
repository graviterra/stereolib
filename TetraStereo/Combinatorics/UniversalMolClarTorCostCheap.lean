import TetraStereo.Combinatorics.UniversalMolClarTorCostReach

/-! # No cheaper physical word introduces a new direction

The two charges are controlled simultaneously. Real product
measurements compress to the local real symmetric span.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {w : Probe} {r : Bool} {s f : ℕ}

theorem logic_eye : Span (Logical r s f) eye :=
  .atom ⟨one,fun _ => by decide,Nat.zero_le _,Nat.zero_le _,pauli_one.symm⟩

theorem diag_sum {M : Obs Bool} (d : Diagonal M) : M false true + M true false = 0 := by
  rw [d false true (by decide),d true false (by decide),add_zero]

theorem diag_difference {M : Obs Bool} (d : Diagonal M) : M false true - M true false = 0 := by
  rw [d false true (by decide),d true false (by decide),sub_zero]

theorem cheap (w : Probe) (g : permitted r w) :
    Span (Logical r (Quantum.weight w) (other Z w)) (cell w) := by
  by_cases e : Quantum.weight w = 0
  · rw [zero_spin e]
    exact logic_eye
  by_cases o : Quantum.weight w = 1
  · rw [single_spin o]
    exact .zero
  have a : 2 ≤ Quantum.weight w := by omega
  apply span_full logic_eye (.atom ⟨Z,fun _ => by decide,a,Nat.zero_le _,rfl⟩)
  · intro n
    have l : 4 ≤ Quantum.weight w := by
      by_contra! small
      exact n (three_spins (by omega))
    have b : 2 ≤ other Z w := by
      by_contra! small
      exact n (diag_sum (few_flips (by omega)))
    exact .atom ⟨X,fun _ => by decide,l,b,rfl⟩
  intro n
  have l : 3 ≤ Quantum.weight w := by
    by_contra! small
    exact n (diag_difference (two_spins (by omega)))
  have b : 2 ≤ other Z w := by
    by_contra! small
    exact n (diag_difference (few_flips (by omega)))
  have p : usable r Y := fun h _ => n (sub_eq_zero.mpr (real_cells w (g h) _ _))
  exact .atom ⟨Y,p,l,b,rfl⟩

theorem local_equivalence {M : Obs Bool} :
    Span (Local r s f) M ↔ Span (Logical r s f) M := by
  constructor
  · intro h
    apply h.bind
    rintro _ ⟨w,g,l,b,rfl⟩
    apply (cheap w g).mono
    rintro _ ⟨a,z,u,v,rfl⟩
    exact ⟨a,z,u.trans l,v.trans b,rfl⟩
  intro h
  apply h.bind
  rintro _ ⟨a,z,l,b,rfl⟩
  apply (reach a z).mono
  rintro _ ⟨w,g,u,v,rfl⟩
  exact ⟨w,g,u.trans l,v.trans b,rfl⟩

assert_kernel_only cheap
assert_kernel_only local_equivalence
end
end TetraStereo.Clar.TorCost
