import TetraStereo.Combinatorics.UniversalSpinFilter

/-!
# Recovering an annihilating polynomial from untwisted moments

For a finite-dimensional Hermitian operator, testing p(H) against the first
d powers of H by trace detects whether p(H) is zero. For an input polynomial
of degree at most d, the trace data required are the moments of orders
0 through 2d - 1. The polynomial itself need not have simple roots.
-/

noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn
open Polynomial Module Module.End LinearMap
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (H : Module.End ℂ V)

theorem reading_aeval (h : H.IsSymmetric) (E : ℂ) (p : ℂ[X]) :
    reading H E (aeval H p) = p.eval E * (finrank ℂ (eigenspace H E) : ℂ) := by
  have hu : Commute H (aeval H p) := by
    rw [aeval_eq_sum_range]
    apply Commute.sum_right
    intro i _
    exact ((Commute.refl H).pow_right i).smul_right _
  have eq : (aeval H p).restrict (preserves H E (aeval H p) hu) =
      p.eval E • (1 : Module.End ℂ (eigenspace H E)) := by
    ext x
    change (aeval H p) (x : V) = p.eval E • (x : V)
    by_cases hx : (x : V) = 0
    · rw [hx, map_zero, smul_zero]
    exact aeval_apply_of_hasEigenvector (show H.HasEigenvector E x from ⟨x.property,hx⟩)
  rw [reading_restrict H E h _ hu, eq, map_smul, trace_one, smul_eq_mul]

theorem strip_degree_lt {E : ℂ} {x : V} (ev : H.HasEigenvector E x) :
    (strip H E).natDegree < finrank ℂ V := by
  have hr : H.charpoly.eval E = 0 := by
    refine Or.resolve_right (smul_eq_zero.1 ?_) ev.2
    rw [← aeval_apply_of_hasEigenvector ev, H.aeval_self_charpoly, zero_apply]
  rw [degree]
  exact Nat.sub_lt (finrank_pos_iff_exists_ne_zero.mpr ⟨x,ev.2⟩)
    ((rootMultiplicity_pos H.charpoly_monic.ne_zero).mpr hr)

/-- A zero residual moment vector implies vanishing at each eigenvalue.
The characteristic polynomial appears only in the proof of sufficiency. -/
theorem annihilator_eval (h : H.IsSymmetric) (p : ℂ[X])
    (mom : ∀ i : ℕ, i < finrank ℂ V → trace ℂ V (H ^ i * aeval H p) = 0)
    {E : ℂ} {x : V} (ev : H.HasEigenvector E x) : p.eval E = 0 := by
  have hr : reading H E (aeval H p) = 0 := by
    unfold reading
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i hi
    have lt := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (strip_degree_lt H ev)
    rw [trace_mul_comm, mom i lt, mul_zero]
  rw [reading_aeval H h] at hr
  have hn : 0 < finrank ℂ (eigenspace H E) := finrank_pos_iff.mpr
    (Submodule.nontrivial_iff_ne_bot.mpr (hasEigenvalue_of_hasEigenvector ev))
  exact (mul_eq_zero.mp hr).resolve_right (Nat.cast_ne_zero.mpr hn.ne')

theorem moment_annihilator (h : H.IsSymmetric) (p : ℂ[X])
    (mom : ∀ i : ℕ, i < finrank ℂ V → trace ℂ V (H ^ i * aeval H p) = 0) :
    aeval H p = 0 := by
  apply (h.eigenvectorBasis rfl).toBasis.ext
  intro i
  have ev := h.hasEigenvector_eigenvectorBasis rfl i
  change (aeval H p) (h.eigenvectorBasis rfl i) = 0
  rw [aeval_apply_of_hasEigenvector ev, annihilator_eval H h p mom ev, zero_smul]

/-- The residual in the finite linear system on the moments. -/
def residual (m : ℕ → ℂ) (p : ℂ[X]) (i : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * m (i + j)

omit [FiniteDimensional ℂ V] in
theorem residual_trace (p : ℂ[X]) (i : ℕ) :
    residual (fun n => trace ℂ V (H ^ n)) p i = trace ℂ V (H ^ i * aeval H p) := by
  rw [aeval_eq_sum_range, Finset.mul_sum, map_sum]
  simp only [residual, pow_add, mul_smul_comm, map_smul, smul_eq_mul]

/-- The zero test for the operator polynomial is a finite set of scalar
moment equations. This test needs neither eigenvectors nor a determinant. -/
theorem annihilator_iff (h : H.IsSymmetric) (p : ℂ[X]) :
    aeval H p = 0 ↔
    ∀ i < finrank ℂ V, residual (fun n => trace ℂ V (H ^ n)) p i = 0 := by
  constructor
  · intro hz i _
    rw [residual_trace, hz, mul_zero, map_zero]
  intro hm
  exact moment_annihilator H h p fun i hi => (residual_trace H p i).symm.trans (hm i hi)

/-- The common roots of the finite moment equations are exactly the spectrum. -/
theorem eigenvalue_iff_moments (h : H.IsSymmetric) (E : ℂ) :
    H.HasEigenvalue E ↔ ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ V →
      (∀ i < finrank ℂ V, residual (fun n => trace ℂ V (H ^ n)) p i = 0) →
      p.eval E = 0 := by
  constructor
  · intro he p _ hm
    obtain ⟨x,ev⟩ := he.exists_hasEigenvector
    exact annihilator_eval H h p (fun i hi => (residual_trace H p i).symm.trans (hm i hi)) ev
  intro allp
  by_contra no
  have hz : aeval H (strip H E) = 0 := by
    apply (h.eigenvectorBasis rfl).toBasis.ext
    intro i
    have ev := h.hasEigenvector_eigenvectorBasis rfl i
    have ne : (h.eigenvalues rfl i : ℂ) ≠ E :=
      fun e => no (e ▸ hasEigenvalue_of_hasEigenvector ev)
    change (aeval H (strip H E)) (h.eigenvectorBasis rfl i) = 0
    rw [aeval_apply_of_hasEigenvector ev, strip_off H E ev ne, zero_smul]
  exact strip_at H E (allp _ (by rw [degree]; exact Nat.sub_le _ _)
    ((annihilator_iff H h _).mp hz))

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
variable (K : Module.End ℂ W)

omit [FiniteDimensional ℂ W] in
theorem transfer_annihilator (h : H.IsSymmetric)
    (mom : ∀ n : ℕ, n < finrank ℂ V + finrank ℂ W → trace ℂ V (H ^ n) = trace ℂ W (K ^ n))
    (p : ℂ[X]) (deg : p.natDegree ≤ finrank ℂ W) (hz : aeval K p = 0) :
    aeval H p = 0 := by
  apply (annihilator_iff H h p).mpr
  intro i hi
  have eq : residual (fun n => trace ℂ V (H ^ n)) p i =
      residual (fun n => trace ℂ W (K ^ n)) p i := by
    apply Finset.sum_congr rfl
    intro j hj
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact congrArg (fun z : ℂ => p.coeff j * z)
      (mom (i+j) (Nat.add_lt_add_of_lt_of_le hi (le.trans deg)))
  rw [eq, residual_trace, hz, mul_zero, map_zero]

theorem eigenvalue_transfer (h : H.IsSymmetric) (k : K.IsSymmetric)
    (mom : ∀ n : ℕ, n < finrank ℂ V + finrank ℂ W → trace ℂ V (H ^ n) = trace ℂ W (K ^ n))
    {E : ℂ} (he : H.HasEigenvalue E) : K.HasEigenvalue E := by
  apply (eigenvalue_iff_moments K k E).mpr
  intro p deg hm
  have ha := transfer_annihilator H K h mom p deg ((annihilator_iff K k p).mpr hm)
  obtain ⟨x,ev⟩ := he.exists_hasEigenvector
  have z := LinearMap.congr_fun ha x
  rw [aeval_apply_of_hasEigenvector ev, zero_apply] at z
  exact (smul_eq_zero.mp z).resolve_right ev.2

/-- Matching moments of orders 0 through 2d - 1 suffice in dimension d. -/
theorem spectrum_moments (h : H.IsSymmetric) (k : K.IsSymmetric)
    (mom : ∀ n : ℕ, n < finrank ℂ V + finrank ℂ W → trace ℂ V (H ^ n) = trace ℂ W (K ^ n)) :
    spectrum ℂ H = spectrum ℂ K := by
  ext E
  rw [← hasEigenvalue_iff_mem_spectrum, ← hasEigenvalue_iff_mem_spectrum]
  exact ⟨eigenvalue_transfer H K h k mom, eigenvalue_transfer K H k h
    (fun n hn => (mom n (by rwa [Nat.add_comm])).symm)⟩

assert_kernel_only eigenvalue_iff_moments
assert_kernel_only annihilator_iff
assert_kernel_only transfer_annihilator
assert_kernel_only spectrum_moments
assert_kernel_only reading_aeval
assert_kernel_only strip_degree_lt
assert_kernel_only annihilator_eval
assert_kernel_only moment_annihilator

end TetraStereo.Combinatorics.SpinReturn
