import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuLower

/-! # Explicit menu bounds between consecutive powers of two
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

open Matching Support
variable {I S T : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Fintype T]
  {E : I → I → Prop} {d n : ℕ}

theorem power_parameters (u : 2^d < n) (v : n ≤ 2^(d+1)) :
    ∃ p q : ℕ, p+1 ≤ n ∧ q+1 ≤ n ∧ (((p+q).choose p : ℕ) : ZMod 2) ≠ 0 ∧
      p+q = 2^(d+1)-1 ∧ (n-(p+1))/2 = n-(2^d+1) ∧ (n-(p+1))/2 ≤ p+q := by
  let p := 2^(d+1)-n
  let q := n-1
  have t : p + q + 1 = 2^(d+1) := by unfold p q; omega
  have r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0 := by
    rw [Fan.row t (by omega)]
    exact one_ne_zero
  rw [pow_succ] at v
  refine ⟨p,q,?_,?_,r,?_,?_,?_⟩ <;> simp only [p,q,pow_succ] <;> omega

theorem power_mixed (c : Chart E) {A : S → Bits I → ℂ} {L : T → Reading (Bits I)}
    (u : 2^d < Fintype.card (Drawing E)) (v : Fintype.card (Drawing E) ≤ 2^(d+1))
    (h : separates E (Sum.elim (fun i => readout (A i)) L)) :
    2^(d+1)-1 + min (Fintype.card S) (Fintype.card (Drawing E)-(2^d+1)) ≤
      Fintype.card S + Fintype.card T := by
  obtain ⟨p,q,a,b,r,e,g,_⟩ := power_parameters u v
  rw [←e,←g]
  exact mixed_lower c a b r h

theorem power_linear (c : Chart E) {L : T → Reading (Bits I)}
    (u : 2^d < Fintype.card (Drawing E)) (v : Fintype.card (Drawing E) ≤ 2^(d+1))
    (h : separates E L) : 2^(d+1)-1 ≤ Fintype.card T := by
  obtain ⟨p,q,a,b,r,e,_,_⟩ := power_parameters u v
  rw [←e]
  exact linear_lower c a b r h

theorem power_rank (c : Chart E) {A : T → Bits I → ℂ}
    (u : 2^d < Fintype.card (Drawing E)) (v : Fintype.card (Drawing E) ≤ 2^(d+1))
    (h : separates E (fun i => readout (A i))) :
    Fintype.card (Drawing E)+2^d-2 ≤ Fintype.card T := by
  obtain ⟨p,q,a,b,r,e,g,m⟩ := power_parameters u v
  have s := rank_lower c a b r m h
  rw [e,g,pow_succ] at s
  omega

assert_kernel_only power_mixed
assert_kernel_only power_linear
assert_kernel_only power_rank
end
end TetraStereo.Clar.Six.Menu
