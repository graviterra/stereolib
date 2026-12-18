import TetraStereo.Combinatorics.UniversalMolClarSixCurveMatching

/-! # A sharp fixed supplement for one more drawing than a power of two
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Quantum Inertia Matching Support
variable {I : Type*} [Fintype I] [DecidableEq I]
  {E : I → I → Prop} {k n d : ℕ}

/-- A menu of k first-outcome probabilities in predetermined product bases,
given every real product reading. The target is pure in the matching span.
The competing ket is completely arbitrary. -/
def Adequate (E : I → I → Prop) (k : ℕ) : Prop :=
  ∃ B : Fin k → Bits I → Product.Row (Sites I),
    (∀ j, Product.Basis (B j)) ∧ ∀ f g : Bits I → ℂ,
      Drawn E (vector f) → Six.Products (vector f) (vector g) →
      (∀ j, Six.probe (Product.effect (B j (fun _ => false))) (gram (vector f)) =
        Six.probe (Product.effect (B j (fun _ => false))) (gram (vector g))) →
      gram (vector f) = gram (vector g)

theorem enough (c : Chart E) (q : Fintype.card (Drawing E) = n) (h : 2 ≤ n) :
    Adequate E (2*n-3) := by
  obtain ⟨R,_,v⟩ := upper c q h
  exact ⟨fun j => basis R (extra j),fun _ => product_basis _ _,v⟩

theorem Adequate.menu (h : Adequate E k) :
    ∃ B : Fin k → Product.Row (Sites I),
      Menu.separates E (fun i => Six.probe (Product.effect (B i))) := by
  obtain ⟨B,_,v⟩ := h
  exact ⟨fun j => B j (fun _ => false),fun f g a _ _ _ _ b => v f g a b⟩

theorem Adequate.lower (h : Adequate E k) (c : Chart E)
    (u : 2^d < Fintype.card (Drawing E)) (v : Fintype.card (Drawing E) ≤ 2^(d+1)) :
    Fintype.card (Drawing E)+2^d-2 ≤ k := by
  obtain ⟨B,b⟩ := h.menu
  have l := Menu.power_rank c (A := fun i => Menu.flattened (B i)) u v b
  rw [Fintype.card_fin] at l
  exact l

theorem sharp (c : Chart E) (q : Fintype.card (Drawing E) = 2^d+1) :
    IsLeast {k | Adequate E k} (2^(d+1)-1) := by
  have p : 0 < 2^d := pow_pos (by decide) _
  have v : Fintype.card (Drawing E) ≤ 2^(d+1) := by rw [pow_succ]; omega
  refine ⟨?_,?_⟩
  · have h := enough c q (by omega)
    rwa [show 2^(d+1)-1 = 2*(2^d+1)-3 by rw [pow_succ]; omega]
  intro k h
  have l := Adequate.lower h c (by omega) v
  rw [pow_succ]
  omega

theorem sharp_scalar {T : Type*} [Fintype T] (c : Chart E)
    (q : Fintype.card (Drawing E) = 2^d+1)
    {L : T → Menu.Reading (Bits I)} (h : Menu.separates E L) :
    2^(d+1)-1 ≤ Fintype.card T := by
  have p : 0 < 2^d := pow_pos (by decide) _
  exact Menu.power_linear c (by omega) (by rw [pow_succ]; omega) h

assert_kernel_only enough
assert_kernel_only Adequate.lower
assert_kernel_only sharp
assert_kernel_only sharp_scalar
end
end TetraStereo.Clar.Six.Curve
