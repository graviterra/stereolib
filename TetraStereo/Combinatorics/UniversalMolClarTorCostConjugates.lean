import TetraStereo.Combinatorics.UniversalMolClarTorCostAmbient

/-! # Real-product data leave a conjugation ambiguity

Two normalized pure states of the uniform fibre agree in every X/Z
setting even when all physical sites may be charged. Thus the real
threshold recovers the real experiment. General states can remain ambiguous.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Spectral (density density_eq_iff)

variable {h t : ℕ}

def phasePoint (h : ℕ) (x : Label h) : ℂ :=
  if x = (fun _ => false) then Complex.I * flat h x else flat h x

theorem phasePoint_flat (h : ℕ) : sameModuli (flat h) (phasePoint h) := by
  intro x
  unfold phasePoint
  split <;> simp

theorem pure_of_flat {v : Label h → ℂ} (d : sameModuli (flat h) v) :
    density (Torus.prepare (vector v)) ∈ pureSet (flat h) ∧
    Spectral.State (density (Torus.prepare (vector v))) := by
  refine ⟨pure_iff.mpr ⟨_,d,(embed_density _).symm⟩,(state_prepared _).mpr ?_⟩
  rw [← (coefficient_table.mpr d).agree diagonal_eye,read_energy,flat_unit]
  norm_num

theorem conjugates_agree {i : ℕ} (A : Ens (Label h) i) :
    RealProducts (Torus.prepare A) (Torus.prepare (conjugate A)) := by
  apply products_iff.mpr
  apply axis_iff.mpr
  intro w p _
  have g := yes.mp p
  have z : Even (yset w).card := by unfold RealWord at g; simp [yset,g]
  rw [Ranks.table_conjugate,Ranks.reflect_even _ _ z]

theorem phasePoint_diff (hp : 1 ≤ h) :
    gram (vector (phasePoint h)) ≠ gram (conjugate (vector (phasePoint h))) := by
  intro e
  let a : Label h := fun _ => false
  let b : Label h := fun _ => true
  have ne : b ≠ a := (endpoints_ne hp).symm
  have m := congrFun (congrFun e a) b
  have k : phasePoint h a = Complex.I * flat h a := if_pos rfl
  have l : phasePoint h b = flat h b := if_neg ne
  rw [Ranks.gram_bar] at m
  simp only [gram,vector,Fintype.sum_unique,k,l,map_mul,flat_real,
    Complex.conj_I,map_neg,neg_neg,neg_mul] at m
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (flat_ne a)) (flat_ne b)
    (by linear_combination -m / 2)

theorem real_ambiguity (hp : 1 ≤ h) : ∃ v w : Label h → ℂ,
    let A := Torus.prepare (vector v)
    let B := Torus.prepare (vector w)
    density A ∈ pureSet (flat h) ∧ density B ∈ pureSet (flat h) ∧
    Spectral.State (density A) ∧ Spectral.State (density B) ∧
    RealProducts A B ∧ (∀ t, Settings true t A B) ∧ density A ≠ density B := by
  let u := phasePoint h
  let v := fun x => conj (u x)
  have q : sameModuli (flat h) v := by
    intro x
    rw [show v x = conj (u x) from rfl,Complex.normSq_conj]
    exact phasePoint_flat h x
  have a := pure_of_flat (phasePoint_flat h)
  have b := pure_of_flat q
  have d := conjugates_agree (vector u)
  refine ⟨u,v,a.1,b.1,a.2,b.2,d,fun t => settings_iff.mpr ?_,?_⟩
  · exact fun w g _ => products_iff.mp d w g (all_flips w)
  · exact mt density_eq_iff.mp (mt prepare_faithful.mp (phasePoint_diff hp))

assert_kernel_only conjugates_agree
assert_kernel_only real_ambiguity
end
end TetraStereo.Clar.TorCost
