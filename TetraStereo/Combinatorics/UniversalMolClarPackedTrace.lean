import TetraStereo.Combinatorics.UniversalMolClarBudgetX

/-! # Replacing the last pivot by the trace

In the reversed row order, the test indexed by zero can be dropped.
A vanishing trace kills the sole column possibly left at that stage.
-/
namespace TetraStereo.Clar.Packed
open Finset Columns MvPolynomial Stripe Masks
open scoped Classical
noncomputable section
variable {n : ℕ} {E : Fin n → Fin n → Prop} {w : Tests n} {b : Decoder}
  {d e : Double E} {f g : Poly (Sites (Fin n))}

def table (a : Double E → ℂ) (z : Bits (Fin n)) := ∑ i, a i * entry i z

theorem Sound.with_trace (ok : Sound E w b) (a : Double E → ℂ)
    (mass : ∑ z, table a z = 0)
    (rel : ∀ k, 0 < k → k < w.width → table a (outcome w k) = 0)
    (skip : ∀ i, key i = b.skip → a i = 0) : ∀ i, a i = 0 := by
  by_contra! bad
  obtain ⟨v,hv⟩ := bad
  obtain ⟨u,hu,high⟩ := (univ.filter fun t => a t ≠ 0).exists_max_image
    (fun t => slot b (double w t)) ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have nz := (mem_filter.mp hu).2
  obtain ⟨lt,pass⟩ := ok.pivot u (fun k => nz (skip _ k))
  by_cases top : 0 < slot b (double w u)
  · have h := rel _ top lt
    rw [table,sum_eq_single_of_mem u (mem_univ _)] at h
    · simp [entry,pass,nz] at h
    intro i _ ne
    by_cases z : a i = 0
    · simp [z]
    have low := high i (mem_filter.mpr ⟨mem_univ _,z⟩)
    have miss : ¬ compatible i (outcome w (slot b (double w u))) := fun k =>
      ne (ok.unique (le_antisymm low (ok.higher lt k (fun f => z (skip i f)))))
    simp [entry,miss]
  have off (z) : table a z = a u * eval (pt z) (column u) := by
    rw [table,sum_eq_single_of_mem u (mem_univ _),corner]
    intro i _ ne
    by_cases m : a i = 0
    · rw [m,zero_mul]
    have low := high i (mem_filter.mpr ⟨mem_univ _,m⟩)
    exact (ne (ok.unique (Nat.le_antisymm low (by omega)))).elim
  simp only [off,←mul_sum] at mass
  apply mul_ne_zero nz (trace_column u)
  unfold traceZ
  convert mass using 6

theorem switch {a : Double E → ℂ} (h : entry d = entry e) (ne : d ≠ e) :
    ∃ t : Double E → ℂ, t e = 0 ∧ table t = table a := by
  let v (k i : Double E) := if i = k then a e else 0
  refine ⟨fun i => a i + v d i - v e i,by simp [v,Ne.symm ne],?_⟩
  funext z
  have p (k : Double E) : ∑ i, v k i * entry i z = a e * entry k z := by
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · simp [v]
    intro j _ nj; simp [v,nj]
  simp only [table,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [p d,p e,h,add_sub_cancel_right]

theorem table_eq {I : Type*} [Fintype I] {F : I → I → Prop} (a b : Double F → ℂ) (z : Bits I)
    (U : Finset (Double F)) (all : ∀ i, i ∈ U) :
    (∑ i ∈ U, (a-b) i * entry i z) = eval (pt z) (combination a) - eval (pt z) (combination b) := by
  rw [eq_univ_of_forall all]
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,combination,map_sum,map_mul,eval_C,corner]

theorem Sound.selected (ok : Sound E w b) (skip : key e = b.skip) (loss : SingleLoss d e)
    (hf : PhysicalData E f) (hg : PhysicalData E g)
    (rel : ∀ k, 0 < k → k < w.width →
      sample (pt (outcome w k)) f = sample (pt (outcome w k)) g) :
    ∀ z, sample (pt z) f = sample (pt z) g := by
  obtain ⟨a,ha⟩ := Columns.coefficients hf.generated
  obtain ⟨c,hc⟩ := Columns.coefficients hg.generated
  obtain ⟨t,te,ht⟩ := switch (a := a-c) loss.same loss.ne
  have eq (z) : table t z = eval (pt z) f - eval (pt z) g := by
    rw [ht,ha,hc]
    unfold table
    exact table_eq a c z _ mem_univ
  have zero : ∀ i, t i = 0 := by
    apply ok.with_trace
    · simp only [eq,sum_sub_distrib,sub_eq_zero]
      have v := hf.trace.trans hg.trace.symm
      unfold traceZ at v
      convert v using 6
    · intro k a c
      rw [eq,sub_eq_zero]
      exact (hf.re _ (point_grid _)).symm.trans
        ((congrArg Complex.ofReal (rel k a c)).trans (hg.re _ (point_grid _)))
    · intro i h
      rw [key_inj (h.trans skip.symm),te]
  intro z
  have q := eq z
  simp only [table,zero,zero_mul,sum_const_zero] at q
  exact congrArg Complex.re (sub_eq_zero.mp q.symm)

assert_kernel_only Sound.with_trace
assert_kernel_only Sound.selected
end
end TetraStereo.Clar.Packed
