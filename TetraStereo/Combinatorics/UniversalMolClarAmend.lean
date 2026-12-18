import TetraStereo.Combinatorics.UniversalMolClarEdgeTest

/-! # One extra probability when exactly one column is duplicated -/
namespace TetraStereo.Clar
open Finset Columns MvPolynomial Stripe
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {d e : Double E}
  {f g : Poly (Sites I)}

theorem SingleLoss.residual (loss : SingleLoss d e)
    (hf : Generated E f) (hg : Generated E g)
    (h : ∀ z, eval (pt z) f = eval (pt z) g) :
    ∃ u : ℂ, f-g = C u * (column d - column e) := by
  obtain ⟨a,rfl⟩ := Columns.coefficients hf
  obtain ⟨b,rfl⟩ := Columns.coefficients hg
  have eq : ∀ z, ∑ i, (a-b) i * entry i z = 0 := by
    intro z
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero]
    simpa only [map_sum,map_mul,eval_C,corner] using h z
  obtain ⟨off,diff⟩ := loss.only _ eq
  have rev : (a-b) e = -(a-b) d := eq_neg_of_add_eq_zero_left (by rw [add_comm,diff])
  refine ⟨(a-b) d,?_⟩
  change combination a - combination b = _
  rw [←subtract,combination,←sum_subset (subset_univ ({d,e} : Finset (Double E)))]
  · rw [sum_pair loss.ne,rev,map_neg,neg_mul,←sub_eq_add_neg,mul_sub]
  intro i _ ni
  simp only [mem_insert,mem_singleton,not_or] at ni
  rw [off i ni.1 ni.2,map_zero,zero_mul]

theorem SingleLoss.amend (loss : SingleLoss d e)
    (hf : Generated E f) (hg : Generated E g)
    (h : ∀ z, eval (pt z) f = eval (pt z) g) {y : Sites I → ℂ}
    (sep : eval y (column d) ≠ eval y (column e)) (eq : eval y f = eval y g) : f = g := by
  obtain ⟨u,m⟩ := loss.residual hf hg h
  have k := congrArg (eval y) m
  rw [map_sub,map_mul,eval_C,map_sub,eq,sub_self] at k
  have z := (mul_eq_zero.mp k.symm).resolve_right (sub_ne_zero.mpr sep)
  exact sub_eq_zero.mp (by rw [m,z,map_zero,zero_mul])

theorem SingleLoss.recover (loss : SingleLoss d e) {i j : I}
    (sep : eval (edgePoint i j) (column d) ≠ eval (edgePoint i j) (column e))
    (hf : PhysicalData E f) (hg : PhysicalData E g)
    (h : ∀ z, sample (pt z) f = sample (pt z) g)
    (k : (edgeEvent i j).probability f = (edgeEvent i j).probability g) : f = g := by
  apply loss.amend hf.generated hg.generated _ sep ((positive_iff hf hg (edgeEvent i j) rfl).mp k)
  exact fun z => (hf.re _ (point_grid z)).symm.trans
    ((congrArg Complex.ofReal (h z)).trans (hg.re _ (point_grid z)))

theorem SingleLoss.sufficient (loss : SingleLoss d e) :
    ∃ w : Event I, w.cost = 2 ∧ ∀ f g, PhysicalData E f → PhysicalData E g →
      (∀ z, sample (pt z) f = sample (pt z) g) →
        w.probability f = w.probability g → f = g := by
  obtain ⟨i,j,k⟩ := separating loss.ne
  exact ⟨edgeEvent i j,edge_cost i j,fun _ _ => loss.recover k⟩

assert_kernel_only SingleLoss.residual
assert_kernel_only SingleLoss.sufficient
end
end TetraStereo.Clar
