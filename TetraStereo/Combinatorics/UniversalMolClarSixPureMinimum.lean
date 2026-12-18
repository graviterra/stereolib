import TetraStereo.Combinatorics.UniversalMolClarSixPureRoutes

/-! # Only one cluster can contain a shortest real discrepancy -/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six Six.Pure Columns Matching MvPolynomial Quantum
open scoped Classical
noncomputable section

variable {r : ℕ} {A : Ens (Bits Idx) r} {a : Coeff G.edge} {b : Fin r → Coeff G.edge}
  {p q : Drawing50}

structure Consistent (a : Coeff G.edge) (b : Fin r → Coeff G.edge) : Prop
    extends Balanced a b where
  supported : ∃ c : Signs → ℂ, aggregate a b = flux graph c

theorem contrast (j : Signs) : (trade j).contrast =
      column (graph j false) - column (graph j true) :=
    congrArg₂ (· - ·) (factor (trade j).p (trade j).q (graph j false) rfl)
      (factor (trade j).r (trade j).s (graph j true) rfl)

theorem generated {I : Type*} [Fintype I] {E : I → I → Prop} (x : Double E → ℂ) :
    Generated E (Stripe.combination x) :=
  Hull.sum _ _ (fun d _ => .scale _ (.atom ⟨d,rfl⟩))

theorem extract {I : Type*} [Fintype I] {E : I → I → Prop} {x y : Double E → ℂ}
    (c : Chart E) (e : Stripe.combination x = Stripe.combination y) : x = y :=
  Stripe.extract c fun _ => by rw [e]

theorem kernel_as_flux (c : Signs → ℂ) :
    kernelForm c = Stripe.combination (flux graph (fun j => c j / gain j)) := by
  refine Eq.trans ?_ (combination_flux (E := G.edge) graph (fun j => c j / gain j)).symm
  exact sum_congr rfl fun j _ => congrArg (C (c j / gain j) * ·) (contrast j)

theorem signed (x : Double50 → ℂ) (z : ∀ t, eval (pt t) (Stripe.combination x) = 0) :
    ∃ c : Signs → ℂ, x = flux graph c := by
  obtain ⟨c,e⟩ := kernel_coordinates (generated x) z
  exact ⟨_,extract Patch50.chart (e.trans (kernel_as_flux c))⟩

theorem of_z (h : Uses A b) (u : RealVec (Support.synthesize a))
    (z : SameZ (vector (Support.synthesize a)) A) : Consistent a b := by
  refine ⟨balanced Patch50.chart h u z,signed _ fun x => ?_⟩
  have f := congrArg (eval (pt x)) (portrait_difference (a := a) h)
  rw [map_sub,portrait_z,portrait_z,z,sub_self,map_mul,eval_C] at f
  exact (mul_eq_zero.mp f.symm).resolve_left (pow_ne_zero _ (by norm_num))

theorem Consistent.minimum (h : Consistent a b) (s : Shortest a b p q) :
    ∃ v, duo p q = graph 5 v := by
  have e : aggregate a b (duo p q) ≠ 0 := by rw [s.value h.toBalanced];exact s.bad
  obtain ⟨c,k⟩ := h.supported
  rw [k] at e
  obtain ⟨j,w,i,v,g,m,d,n⟩ := cluster separated e
  rw [←k] at n
  obtain ⟨x,y,t,o⟩ := member n
  rw [←g] at d
  have l := exception g.symm t m d (impossible h.toBalanced s o)
  exact ⟨w,l ▸ g.symm⟩

assert_kernel_only of_z
assert_kernel_only Consistent.minimum
end
end TetraStereo.Clar.Patch50.Rigidity
