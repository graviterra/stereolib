import TetraStereo.Combinatorics.UniversalMolResonancePhaseRoots
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Trial energies for an orthogonal basis of unequal lengths

Let the i-th basis vector have squared norm wᵢ. In these coordinates
the Hamiltonian is symmetric with respect to the weighted inner product.
Apply the Rayleigh principle after changing to unit basis vectors.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

open Metric

variable {n : ℕ}

private theorem symmetric_trial (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (sym : A.IsHermitian) (nz : v ≠ 0) :
    ∃ E, Mode A E ∧ E * (∑ i, v i ^ 2) ≤ ∑ i, v i * ∑ j, A i j * v j := by
  let T := (Matrix.isHermitian_iff_isSymmetric.mp sym).toSelfAdjoint
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have xn : x ≠ 0 := by
    intro hx
    exact nz (congrArg WithLp.ofLp hx)
  have xs : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) ‖x‖ := by simp
  obtain ⟨y,ys,low⟩ := (isCompact_sphere _ _).exists_isMinOn ⟨x,xs⟩
    T.val.reApplyInnerSelf_continuous.continuousOn
  have norm : ‖y‖ = ‖x‖ := by simpa using ys
  have yn : y ≠ 0 := by
    intro hy
    exact xn (norm_eq_zero.mp (by rw [← norm,hy,norm_zero]))
  have localMin : IsMinOn T.val.reApplyInnerSelf (sphere 0 ‖y‖) y := by
    rw [norm]
    exact low
  let E := T.val.rayleighQuotient y
  have ey : T.val y = E • y :=
    T.prop.eq_smul_self_of_isLocalExtrOn (Or.inl localMin.localize)
  refine ⟨E,⟨WithLp.ofLp y,?_,?_⟩,?_⟩
  · intro z
    exact yn (congrArg (WithLp.toLp 2) z)
  · intro i
    exact congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i) ey
  · have nv : ‖x‖ ^ 2 = ∑ i, v i ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq,x,Real.norm_eq_abs]
    have eq : E * ‖y‖ ^ 2 = T.val.reApplyInnerSelf y :=
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr yn))
    rw [← nv,← norm,eq]
    apply (low xs).trans
    change inner ℝ (A.toEuclideanLin x) x ≤ _
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    exact le_rfl

/-- A weighted trial quotient bounds some actual eigenvalue from above. -/
theorem trial (A : Matrix (Fin n) (Fin n) ℝ) (w v : Fin n → ℝ)
    (pos : ∀ i, 0 < w i) (sym : ∀ i j, w i * A i j = w j * A j i) (nz : v ≠ 0) :
    ∃ E, Mode A E ∧ E * (∑ i, w i * v i ^ 2) ≤ ∑ i, w i * v i * ∑ j, A i j * v j := by
  let d := fun i => Real.sqrt (w i)
  have dn (i) : d i ≠ 0 := (Real.sqrt_pos.mpr (pos i)).ne'
  have ds (i) : d i ^ 2 = w i := Real.sq_sqrt (pos i).le
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => d i * A i j / d j
  have hs : S.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,S,Matrix.of_apply]
    rw [div_eq_div_iff (dn i) (dn j)]
    calc
      _ = d j ^ 2 * A j i := by ring
      _ = d i ^ 2 * A i j := by rw [ds,ds,sym]
      _ = _ := by ring
  have transform (u : Fin n → ℝ) (i) :
      (∑ j, S i j * u j) = d i * ∑ j, A i j * (u j / d j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change d i * A i j / d j * u j = _
    ring
  let x := fun i => d i * v i
  have xn : x ≠ 0 := by
    intro h
    apply nz
    funext i
    exact (mul_eq_zero.mp (show d i * v i = 0 from congrFun h i)).resolve_left (dn i)
  obtain ⟨E,⟨u,un,hu⟩,bound⟩ := symmetric_trial S x hs xn
  refine ⟨E,⟨fun i => u i / d i,?_,?_⟩,?_⟩
  · intro h
    apply un
    funext i
    exact (div_eq_zero_iff.mp (show u i / d i = 0 from congrFun h i)).resolve_right (dn i)
  · intro i
    have hi := hu i
    rw [transform] at hi
    apply mul_left_cancel₀ (dn i)
    rw [hi]
    field_simp [dn i]
  · have hx (i) : x i ^ 2 = w i * v i ^ 2 := by rw [show x i = d i * v i from rfl,mul_pow,ds]
    have ex (i) : x i * (∑ j, S i j * x j) = w i * v i * ∑ j, A i j * v j := by
      rw [transform]
      have back (j) : x j / d j = v j := mul_div_cancel_left₀ _ (dn j)
      simp only [back]
      rw [← ds]
      unfold x
      ring
    simpa only [hx,ex] using bound

assert_kernel_only trial

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
