import TetraStereo.Combinatorics.UniversalMolResonancePhaseDiagram
import TetraStereo.Combinatorics.UniversalMolResonancePhaseRayleigh
import Mathlib.Analysis.Complex.Norm

/-!
# The ground-state criterion bounds every trial state

In the product basis each exchange is a linear combination of the identity
and an involutive permutation. The uniform field is diagonal. Hence the
full real Hamiltonian is symmetric. The Rayleigh principle compares its
lowest eigenvalue to the expectation on *any* real state. For a complex
state the same bound follows by treating its real and imaginary parts
separately. No normalization convention or preferred spin is required.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
noncomputable section
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

/-- An entry of the full product-basis Hamiltonian. -/
def entry (x y z B : ℝ) (s t : Config) : ℝ :=
  actionR x y z B (fun r => if r = t then 1 else 0) s

theorem entry_symm (x y z B : ℝ) (s t : Config) :
    entry x y z B s t = entry x y z B t s := by
  by_cases h : s = t
  · rw [h]
  have swap (e : Edge) : swapAt s e = t ↔ swapAt t e = s := by
    have inv (u : Config) : swapAt (swapAt u e) e = u := by
      funext i
      simp [swapAt]
    constructor <;> rintro rfl <;> exact inv _
  simp only [entry,actionR,if_neg h,if_neg (Ne.symm h),swap,mul_zero]

theorem entry_action (x y z B : ℝ) (v : Config → ℝ) (s : Config) :
    (∑ t, entry x y z B s t * v t) = actionR x y z B v s := by
  let d : Config → Config → ℝ := fun t r => if r = t then 1 else 0
  have delta (r : Config) : (∑ t, d t r * v t) = v r := by
    simp [d,ite_mul]
  have ex (L : List Edge) :
      (∑ t, (L.map fun e => couplings x y z e *
        (2 * d t (swapAt s e) - d t s)).sum * v t) =
      (L.map fun e => couplings x y z e * (2 * v (swapAt s e) - v s)).sum := by
    induction L with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ih]
      simp only [mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib,delta]
  change (∑ t, actionR x y z B (d t) s * v t) = _
  simp only [actionR,sub_mul,div_mul_eq_mul_div,Finset.sum_sub_distrib,← Finset.sum_div]
  rw [ex]
  simp only [mul_assoc,← Finset.mul_sum,delta]

/-- Every nonzero real trial vector gives an upper bound on some eigenvalue. -/
theorem variational (x y z B : ℝ) (v : Config → ℝ) (nz : v ≠ 0) :
    ∃ E, EigenAt x y z B E ∧
      E * (∑ s, v s ^ 2) ≤ ∑ s, v s * actionR x y z B v s := by
  let n := Fintype.card Config
  let e : Fin n ≃ Config := (Fintype.equivFin Config).symm
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => entry x y z B (e i) (e j)
  have sym (i j : Fin n) : 1 * M i j = 1 * M j i := by
    rw [one_mul,one_mul]
    exact entry_symm x y z B _ _
  have av (u : Config → ℝ) (i : Fin n) :
      (∑ j, M i j * u (e j)) = actionR x y z B u (e i) := by
    rw [← entry_action]
    exact e.sum_comp (fun t => entry x y z B (e i) t * u t)
  have nv : (fun i => v (e i)) ≠ 0 := by
    intro h
    apply nz
    funext s
    obtain ⟨i,rfl⟩ := e.surjective s
    exact congrFun h i
  obtain ⟨E,⟨u,nu,eu⟩,b⟩ :=
    trial M (fun _ => 1) (fun i => v (e i)) (fun _ => one_pos) sym nv
  let w : Config → ℝ := fun s => u (e.symm s)
  have back (i : Fin n) : w (e i) = u i := by simp [w]
  refine ⟨E,⟨w,?_,?_⟩,?_⟩
  · intro z
    apply nu
    funext i
    rw [← back,z]
    rfl
  · funext s
    obtain ⟨i,rfl⟩ := e.surjective s
    rw [← av w i]
    simp only [back,Pi.smul_apply,smul_eq_mul,eu]
  · rw [← e.sum_comp (fun s => v s ^ 2),
      ← e.sum_comp (fun s => v s * actionR x y z B v s)]
    simpa only [one_mul,av] using b

/-- Equivalence of minimizing among all eigenvectors and all real trials. -/
theorem physical_iff_trials (x y z B : ℝ) (t : Fin 4) (m F : ℝ) :
    PhysicalGround x y z B t m F ↔ Joint x y z B t m F ∧
      ∀ v : Config → ℝ, F * (∑ s, v s ^ 2) ≤ ∑ s, v s * actionR x y z B v s := by
  unfold PhysicalGround
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro low v
    by_cases h : v = 0
    · simp [h]
    obtain ⟨E,e,b⟩ := variational x y z B v h
    exact (mul_le_mul_of_nonneg_right (low E e)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans b
  · rintro bound G ⟨v,nz,ev⟩
    have pos : 0 < ∑ s, v s ^ 2 := by
      obtain ⟨s,ne⟩ := Function.ne_iff.mp nz
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨s,Finset.mem_univ _,sq_pos_of_ne_zero ne⟩
    apply le_of_mul_le_mul_right _ pos
    apply (bound v).trans
    rw [ev,Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro s _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

/-- Complex-linear extension in the same product basis. -/
def actionC (x y z B : ℝ) (v : Config → ℂ) (s : Config) : ℂ :=
  ∑ t, (entry x y z B s t : ℂ) * v t

/-- Expectation numerator. The input need not be normalized. -/
def energyC (x y z B : ℝ) (v : Config → ℂ) : ℂ :=
  ∑ s, conj (v s) * actionC x y z B v s

private theorem re_sum (f : Config → ℂ) :
    (∑ s, f s).re = ∑ s, (f s).re :=
  map_sum Complex.reAddGroupHom f Finset.univ

private theorem im_sum (f : Config → ℂ) :
    (∑ s, f s).im = ∑ s, (f s).im :=
  map_sum Complex.imAddGroupHom f Finset.univ

theorem actionC_re (x y z B : ℝ) (v : Config → ℂ) (s : Config) :
    (actionC x y z B v s).re = actionR x y z B (fun t => (v t).re) s := by
  simp only [actionC,re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,entry_action]

theorem actionC_im (x y z B : ℝ) (v : Config → ℂ) (s : Config) :
    (actionC x y z B v s).im = actionR x y z B (fun t => (v t).im) s := by
  simp only [actionC,im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,entry_action]

theorem energyC_re (x y z B : ℝ) (v : Config → ℂ) :
    (energyC x y z B v).re =
      (∑ s, (v s).re * actionR x y z B (fun t => (v t).re) s) +
      (∑ s, (v s).im * actionR x y z B (fun t => (v t).im) s) := by
  simp only [energyC,re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    actionC_re,actionC_im,neg_mul,sub_neg_eq_add,Finset.sum_add_distrib]

theorem energyC_real (x y z B : ℝ) (v : Config → ℂ) :
    (energyC x y z B v).im = 0 := by
  simp only [energyC,im_sum,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    actionC_re,actionC_im,neg_mul,← sub_eq_add_neg,Finset.sum_sub_distrib,sub_eq_zero]
  simp only [← entry_action,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [entry_symm x y z B t s]
  ring

/-- The same physical ground criterion compares with every complex
amplitude vector, including superpositions of different total spins. -/
theorem physical_iff_complex_trials (x y z B : ℝ) (t : Fin 4) (m F : ℝ) :
    PhysicalGround x y z B t m F ↔ Joint x y z B t m F ∧
      ∀ v : Config → ℂ, F * (∑ s, ‖v s‖ ^ 2) ≤ (energyC x y z B v).re := by
  rw [physical_iff_trials]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h v
    have bound := add_le_add (h (fun s => (v s).re)) (h (fun s => (v s).im))
    rw [energyC_re]
    simp only [Complex.sq_norm,Complex.normSq_apply,Finset.sum_add_distrib,mul_add]
    simpa only [sq] using bound
  · intro h v
    have bound := h (fun s => (v s : ℂ))
    simp only [Complex.sq_norm] at bound
    simpa only [energyC_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      Finset.sum_const_zero,add_zero,Complex.normSq_apply,sq] using bound

/-- Apply a real operator to both quadratures of a complex amplitude. -/
def extendC (L : (Config → ℝ) → Config → ℝ) (v : Config → ℂ) (s : Config) : ℂ :=
  ⟨L (fun r => (v r).re) s,L (fun r => (v r).im) s⟩

theorem actionC_extension (x y z B : ℝ) : actionC x y z B = extendC (actionR x y z B) := by
  funext v s
  exact Complex.ext (actionC_re x y z B v s) (actionC_im x y z B v s)

def JointC (x y z B : ℝ) (t : Fin 4) (m F : ℝ) : Prop :=
  ∃ v : Config → ℂ, v ≠ 0 ∧ actionC x y z B v = (F : ℂ) • v ∧
    extendC spinSq v = (quantum t : ℂ) • v ∧ extendC longitudinal v = (m : ℂ) • v

private theorem eig_extend (L : (Config → ℝ) → Config → ℝ) (v : Config → ℂ) (F : ℝ) :
    extendC L v = (F : ℂ) • v ↔
      L (fun s => (v s).re) = F • (fun s => (v s).re) ∧
      L (fun s => (v s).im) = F • (fun s => (v s).im) := by
  constructor
  · intro h
    constructor
    · funext s
      simpa only [extendC,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re (congrFun h s)
    · funext s
      simpa only [extendC,Pi.smul_apply,smul_eq_mul,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero] using congrArg Complex.im (congrFun h s)
  · rintro ⟨a,b⟩
    funext s
    apply Complex.ext
    · simpa only [extendC,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero] using congrFun a s
    · simpa only [extendC,Pi.smul_apply,smul_eq_mul,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero] using congrFun b s

/-- Real and complex amplitudes yield precisely the same joint labels. -/
theorem jointC_iff (x y z B : ℝ) (t : Fin 4) (m F : ℝ) :
    JointC x y z B t m F ↔ Joint x y z B t m F := by
  simp only [JointC,actionC_extension,eig_extend]
  constructor
  · rintro ⟨v,nz,ha,hs,hm⟩
    by_cases h : (fun s => (v s).re) = 0
    · refine ⟨_,?_,ha.2,hs.2,hm.2⟩
      intro g
      apply nz
      funext s
      exact Complex.ext (congrFun h s) (congrFun g s)
    exact ⟨_,h,ha.1,hs.1,hm.1⟩
  · rintro ⟨v,nz,ha,hs,hm⟩
    refine ⟨fun s => (v s : ℂ),?_,⟨ha,?_⟩,⟨hs,?_⟩,⟨hm,?_⟩⟩
    · intro h
      apply nz
      funext s
      exact congrArg Complex.re (congrFun h s)
    · funext s
      rw [← entry_action]
      simp
    · funext s
      simp [spinSq,pairs,model,strong,base,weak]
    · funext s
      simp [longitudinal]

/-- Ground spin determined by all complex trial vectors in the original
64-dimensional space, with no restrictions on the signs of x, y, z, B. -/
theorem diagram_complex (x y z B : ℝ) (t : Fin 4) :
    (∃ m F, JointC x y z B t m F ∧
      ∀ v : Config → ℂ, F * (∑ s, ‖v s‖ ^ 2) ≤ (energyC x y z B v).re) ↔
    Wins (low x y z) B t := by
  rw [← diagram]
  simp only [GroundSpin,physical_iff_complex_trials,jointC_iff]

assert_kernel_only actionC_extension
assert_kernel_only jointC_iff
assert_kernel_only diagram_complex
assert_kernel_only actionC_re
assert_kernel_only actionC_im
assert_kernel_only energyC_re
assert_kernel_only energyC_real
assert_kernel_only physical_iff_complex_trials
assert_kernel_only entry_symm
assert_kernel_only entry_action
assert_kernel_only variational
assert_kernel_only physical_iff_trials
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
