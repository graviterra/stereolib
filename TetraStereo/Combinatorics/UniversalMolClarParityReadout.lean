import TetraStereo.Combinatorics.UniversalMolClarParityPhase

/-! # Real readouts and uniqueness up to phase and conjugation

These hypotheses include intensities of complex linear forms
with real coefficients and the norm from a real Gram matrix.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section

structure Readout (D : Type*) [Fintype D] where
  read : (D → ℂ) → ℝ
  smooth : ContDiff ℝ 1 read
  scale : ∀ (u : ℂ) a, read (u • a) = Complex.normSq u * read a
  real : ∀ a, read (fun i => conj (a i)) = read a

variable {D Ω : Type*} [Fintype D] {q : Readout D} {W : Ω → Readout D} {a b : D → ℂ}

def silent (D : Type*) [Fintype D] : Readout D where
  read _ := 0
  smooth := contDiff_const
  scale _ _ := (mul_zero _).symm
  real _ := rfl

def Determined (q : Readout D) (W : Ω → Readout D) (a : D → ℂ) :=
  ∀ b, q.read b = q.read a → (∀ i, (W i).read b = (W i).read a) → Aligned a b

omit [Fintype D] in
theorem aligned_smul (h : Aligned a b) {t : ℂ} (n : t ≠ 0) :
    Aligned (t • a) (t • b) := by
  obtain ⟨u,p,e|e⟩ := h
  · exact ⟨u,p,.inl (by rw [e,smul_comm])⟩
  refine ⟨t*u / conj t,?_,.inr ?_⟩
  · rw [Complex.normSq_div,map_mul,p,mul_one,Complex.normSq_conj]
    exact div_self (Complex.normSq_pos.mpr n).ne'
  have c : conj t ≠ 0 := by simpa
  rw [e]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  rw [←mul_assoc,←mul_assoc,div_mul_cancel₀ _ c]

theorem Determined.smul (h : Determined q W a) {t : ℂ} (n : t ≠ 0) :
    Determined q W (t • a) := by
  intro b u v
  have reduce (R : Readout D) (e : R.read b = R.read (t • a)) :
      R.read (t⁻¹ • b) = R.read a := by
    rw [R.scale,e,←R.scale,inv_smul_smul₀ n]
  have e := aligned_smul (h _ (reduce q u) (fun i => reduce _ (v i))) n
  rwa [smul_inv_smul₀ n] at e

theorem centered {r : D} {z : Space (Axes r)} (p : z ∈ positive (Axes r))
    (d : ∃ᶠ a in 𝓝 (emit r z), Determined q W a) :
    ∃ᶠ y in 𝓝 z, Determined q W (emit r y) := by
  intro fail
  apply d
  have nz : emit r z r ≠ 0 := by
    rw [emit_root]
    exact Complex.ofReal_ne_zero.mpr (p _).ne'
  have near : ∀ᶠ a in 𝓝 (emit r z), a r ≠ 0 :=
    ((continuous_apply r).tendsto _).eventually (eventually_ne_nhds nz)
  filter_upwards [(center_tendsto p).eventually fail,near] with a bad n
  intro h
  apply bad
  rw [emit_center]
  have k := rotate_unit n
  exact h.smul (fun e => by simp [e] at k)

assert_kernel_only centered
end
end TetraStereo.Clar.Parity
