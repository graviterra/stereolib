import TetraStereo.Combinatorics.UniversalMolClarFixedBasis

/-! # A complete list of probabilities in one fixed setting -/
namespace TetraStereo.Clar.Packed
open Finset Columns MvPolynomial Stripe
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {n : ℕ}
  {x : ℕ → Sites I → ℂ} {f g : Poly (Sites I)}

def observed (E : I → I → Prop) (x : ℕ → Sites I → ℂ) (k : Fin n) (d : Double E) :=
  eval (x k.val) (column d)

def augmentedRow (E : I → I → Prop) (x : ℕ → Sites I → ℂ)
    (k : Option (Fin n)) (d : Double E) :=
  Option.elim k (traceZ (column d)) fun j => observed E x j d

theorem Triangular.independent (h : Triangular E n x) : Free (observed (n := n) E x) := by
  intro a eq
  by_contra! bad
  obtain ⟨i,ne⟩ := bad
  obtain ⟨k,hk,hi⟩ := (univ.filter fun j => a j ≠ 0).exists_max_image id
    ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨d,hit,earlier⟩ := h k.val k.isLt
  have r := eq d
  rw [sum_eq_single_of_mem k (mem_univ _)] at r
  · exact mul_ne_zero (mem_filter.mp hk).2 hit r
  intro j _ jk
  by_cases t : a j = 0
  · rw [t,zero_mul]
  have l : j < k := lt_of_le_of_ne (hi j (mem_filter.mpr ⟨mem_univ _,t⟩)) jk
  rw [observed,earlier j l,mul_zero]

theorem Triangular.delete (h : Triangular E (n+1) x) :
    Free (augmentedRow (n := n) E x) := by
  intro a eq
  have u (d) : a none * traceZ (column d) + ∑ j : Fin n, a (some j) * observed E x j d = 0 := by
    simpa only [Fintype.sum_option,augmentedRow,Option.elim_some,Option.elim_none] using eq d
  have zero : a none = 0 := by
    obtain ⟨d,_,off⟩ := h n (by omega)
    have k := u d
    have t (j : Fin n) : observed E x j d = 0 := off _ j.isLt
    simp only [t,mul_zero,sum_const_zero,add_zero] at k
    exact (mul_eq_zero.mp k).resolve_right (trace_column _)
  simp only [zero,zero_mul,zero_add] at u
  have prev : Triangular E n x := fun j hj => h j (by omega)
  rintro (_|j)
  · exact zero
  exact prev.independent (fun k => a (some k)) u j

theorem Triangular.complete (h : Triangular E (n+1) x)
    (size : Nat.card (Double E) ≤ n+1) (c : Chart E) {T : Fin n → Event I}
    (pos : ∀ i, (T i).neg = []) (site : ∀ i, (T i).y = x i.val) :
    Complete E (fun i => (T i).probability) := by
  intro f g hf hg obs
  obtain ⟨a,hits,mass⟩ := equations hf hg
  have zero : ∀ d, a d = 0 := by
    apply h.delete.solve (by simpa using size)
    rintro (_|k)
    · exact mass
    have t := (positive_iff hf hg (T k) (pos k)).mp (obs k)
    rw [site k] at t
    exact (hits _).symm.trans (sub_eq_zero.mpr t)
  apply Stripe.recover c hf.generated hg.generated
  intro d
  have t := hits (probe c d)
  simpa only [zero,zero_mul,sum_const_zero,sub_eq_zero] using t

theorem Triangular.raw (h : Triangular E n x) (size : Nat.card (Double E) ≤ n)
    (hf : Generated E f) (hg : Generated E g)
    (hits : ∀ k : Fin n, eval (x k.val) f = eval (x k.val) g) : f = g := by
  obtain ⟨a,rfl⟩ := Columns.coefficients hf
  obtain ⟨b,rfl⟩ := Columns.coefficients hg
  have z : ∀ d, (a-b) d = 0 := by
    apply h.independent.solve (by simpa using size)
    intro k
    simp only [observed,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero]
    simpa only [map_sum,map_mul,eval_C] using hits k
  rw [sub_eq_zero.mp (show a-b = 0 from funext z)]

assert_kernel_only Triangular.delete
assert_kernel_only Triangular.complete
assert_kernel_only Triangular.raw

theorem Triangular.ratios (h : Triangular E n x) (size : Nat.card (Double E) ≤ n)
    {T : Fin n → Event I} (pos : ∀ i, (T i).neg = [])
    (site : ∀ i, (T i).y = x i.val) (hf : PhysicalData E f) (hg : PhysicalData E g)
    (r : ℝ) (eq : ∀ i, (T i).probability f = r * (T i).probability g) :
    r = 1 ∧ f = g := by
  have main : f = C (r : ℂ) * g := by
    apply h.raw size hf.generated (Hull.scale _ hg.generated)
    intro k
    rw [←site k,map_mul,eval_C]
    have hit := eq k
    simp only [Event.probability,pos,LinearMap.smul_apply,smul_eq_mul,Stripe.read] at hit
    rw [mul_left_comm r] at hit
    have nz : (2:ℝ) ^ (univ.filter fun i => (T k).y i = 0).card ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    have factor : (eval (T k).y f).re = r * (eval (T k).y g).re :=
      mul_left_cancel₀ nz hit
    simpa only [Complex.ofReal_mul,hf.re _ (T k).grid,hg.re _ (T k).grid] using
      congrArg Complex.ofReal factor
  have mass := congrArg traceZ main
  have mul : traceZ (C (r : ℂ) * g) = (r:ℂ) * traceZ g := by
    simp only [traceZ,map_mul,eval_C,mul_sum]
  rw [hf.trace,mul,hg.trace,mul_one] at mass
  have one : r = 1 := by exact_mod_cast mass.symm
  exact ⟨one,by simpa only [one,Complex.ofReal_one,map_one,one_mul] using main⟩

assert_kernel_only Triangular.ratios

end
end TetraStereo.Clar.Packed
