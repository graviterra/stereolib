import TetraStereo.Combinatorics.UniversalMolClarSixMasterClassification

/-! # A polynomial supplement after the full real line and its erasures
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {S : Finset ℂ} {n : ℕ}

def Panel (n : ℕ) (S : Finset ℂ) :=
  ∀ P Q : ℂ[X], P.natDegree ≤ n → Q.natDegree ≤ n → axis P = axis Q → Agree P Q S →
    ∃ c : ℂ, Complex.normSq c = 1 ∧ P = C c * Q

theorem of_flexible (h : Flexible n S) : Panel n S :=
  fun _ _ p _ => h.recover p

theorem Panel.reduce (h : Panel (n+1) S) (z : ℂ) : Panel n (S.erase z) := by
  intro P Q p q a b
  let H : ℂ[X] := X-C z
  have l : H.natDegree = 1 := natDegree_X_sub_C _
  have d : H ≠ 0 := X_sub_C_ne_zero z
  have e : axis (H*P) = axis (H*Q) := by rw [axis_mul,axis_mul,a]
  have t : Agree (H*P) (H*Q) S := by
    intro w u
    rw [eval_mul,eval_mul,map_mul,map_mul]
    by_cases y : w = z
    · simp [H,y]
    rw [b w (mem_erase.mpr ⟨y,u⟩)]
  obtain ⟨c,v,s⟩ := h _ _ (natDegree_mul_le.trans (by omega))
    (natDegree_mul_le.trans (by omega)) e t
  rw [mul_left_comm (C c)] at s
  exact ⟨c,v,mul_left_cancel₀ d s⟩

theorem height (x : Fin (n+1) → ℂ) : (morph x).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

theorem Panel.signals (h : Panel n S) {x y : Fin (n+1) → ℂ}
    (a : ∀ j : Fin (2*n+1), Complex.normSq (innerValue (moment (n+1) (base j)) x) =
       Complex.normSq (innerValue (moment (n+1) (base j)) y))
    (b : ∀ z ∈ S, Complex.normSq (innerValue (moment (n+1) z) x) =
       Complex.normSq (innerValue (moment (n+1) z) y)) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y := by
  have r (u : Fin (n+1) → ℂ) : (axis (morph u)).natDegree < 2*n+1 := by
    refine natDegree_mul_le.trans_lt ?_
    have t := mate_degree (morph u)
    have l := height u
    omega
  have e : axis (morph x) = axis (morph y) :=
    interpolate (point_inj _) (fun j => by
      rw [axis_real,axis_real,morph_eval,morph_eval]
      exact congrArg Complex.ofReal (a j)) (r x) (r y)
  obtain ⟨c,v,t⟩ := h _ _ (height x) (height y) e fun z m => by
    rw [morph_eval,morph_eval]; exact b z m
  refine ⟨c,v,?_⟩
  funext i
  rw [←morph_coeff x i,t,coeff_C_mul,morph_coeff]
  rfl

assert_kernel_only Panel.reduce
assert_kernel_only Panel.signals
end
end TetraStereo.Clar.Six.Double
