import TetraStereo.Combinatorics.UniversalMolClarPhysicalAmend

/-! # Conversion from an unnormalized polynomial sample

The opposite-side stored ++ sample is the laboratory event + on
the right and - on the left. Its intensity is multiplied by four,
and also by the absolute square of the wavefunction prefactor.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {v : Bits I → ℂ}
  {f : Poly (Sites I)} {c : ℂ}

theorem edge_scale (e : Support.convert v = Matching.outcomes (C c * f))
    (t : Thin f) (i j : I) :
    read (vector v) (edgeTest i j false true) =
      (4 * (conj c * c)) * eval (Stripe.edgePoint i j) (normSq f) := by
  let g : Fin 1 → Poly (Sites I) := fun _ => C c * f
  have u : ∀ k, Thin (g k) := fun _ b => (degreeOf_C_mul_le f b c).trans (t b)
  have p := event_lab (A := vector v) (Stripe.edgeEvent i j) u (fun _ => e)
  rw [edge_axes,edge_outcome,Stripe.Event.ensemble _ u,Fintype.sum_unique] at p
  change read (vector v) (edgeTest i j false true) =
    (((2:ℝ)^(Stripe.edgeEvent i j).cost *
      Complex.normSq (eval (Stripe.edgePoint i j) (C c * f)) : ℝ) : ℂ) at p
  have h : ∀ b, conj (Stripe.edgePoint i j b) = Stripe.edgePoint i j b :=
    realGrid (Stripe.edgeEvent i j).grid
  rw [p,Stripe.edge_cost,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    Complex.normSq_eq_conj_mul_self,map_mul,eval_C,map_mul,normSq,map_mul,evalBar h]
  ring

theorem edge_scale_dimer (e : Support.convert v =
    Matching.outcomes (C (Dimer.d ^ Fintype.card I) * f)) (t : Thin f) (i j : I) :
    read (vector v) (edgeTest i j false true) =
      (4 / 2^Fintype.card I) * eval (Stripe.edgePoint i j) (normSq f) := by
  rw [edge_scale e t,map_pow,Dimer.d_real,←mul_pow,Dimer.d_sq,inv_pow,div_eq_mul_inv]

assert_kernel_only edge_scale
assert_kernel_only edge_scale_dimer
end
end TetraStereo.Clar.Physical
