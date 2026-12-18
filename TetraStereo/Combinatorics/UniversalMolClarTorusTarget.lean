import TetraStereo.Combinatorics.UniversalMolClarTorusFrames

/-! # Unit targets of every support size

Choose n code labels, each with probability 1/n. The physical support
is contained in the matching space of the full graph, and every density
matrix of the corresponding mixed singlet fiber has unit trace.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density_apply density_pos)
open scoped Matrix ComplexOrder
variable {h n : ℕ} {w : Label h → ℂ}

def selected (e : Fin n ↪ Label h) (s : Label h) : ℂ :=
  if s ∈ Set.range e then ↑(Real.sqrt (n:ℝ)⁻¹) else 0

theorem selected_nonzero (e : Fin n ↪ Label h) (p : 0 < n) (s : Label h) :
    selected e s ≠ 0 ↔ s ∈ Set.range e := by
  simp [selected,p.ne']

theorem selected_count (e : Fin n ↪ Label h) (p : 0 < n) :
    count (selected e) = n := by
  let t : Fin n → Active (selected e) :=
    fun i => ⟨e i,(selected_nonzero e p _).mpr ⟨i,rfl⟩⟩
  have b : Function.Bijective t := by
    constructor
    · exact fun _ _ y => e.injective (congrArg Subtype.val y)
    intro s
    obtain ⟨i,m⟩ := (selected_nonzero e p _).mp s.property
    exact ⟨i,Subtype.ext m⟩
  exact (Fintype.card_congr (Equiv.ofBijective _ b)).symm.trans (Fintype.card_fin n)

theorem selected_uniform (e : Fin n ↪ Label h) (p : 0 < n) : UniformOn (selected e) := by
  intro s
  have b : (0:ℝ) < (n:ℝ) := by exact_mod_cast p
  rw [selected_count e p,selected,if_pos ((selected_nonzero e p _).mp s.property),
    Complex.normSq_ofReal,Real.mul_self_sqrt (inv_pos.mpr b).le,mul_inv_cancel₀ b.ne']

theorem normalized (p : 0 < count w) (a : UniformOn w) :
    energy (vector (superpose w)) = 1 := by
  have z : (0:ℝ) < count w := by exact_mod_cast p
  let e : Fin (count w) ≃ Active w := (Fintype.equivFin (Active w)).symm
  have v (i) : Complex.normSq (w (e i).val) = (count w : ℝ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (a _)).symm
  rw [← prepare_pure,prepare_energy]
  simp only [energy,vector,Fintype.sum_unique]
  rw [sum_active e]
  · simp only [v,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ z.ne']
  intro s t
  rw [t,map_zero]

theorem valid_state {M} (u : energy (vector (superpose w)) = 1) (m : M ∈ mixed w) :
    Quantum.Spectral.State M := by
  obtain ⟨t,B,_,k,rfl⟩ := m
  refine ⟨density_pos _,?_⟩
  rw [prepare_pure] at k
  unfold SameZ at k
  change ∑ x, Quantum.Spectral.density B x x = (1:ℂ)
  simp only [density_apply,← k,Support.row_mass,← Complex.ofReal_sum]
  exact_mod_cast u

assert_kernel_only selected_count
assert_kernel_only selected_uniform
assert_kernel_only normalized
assert_kernel_only valid_state
end
end TetraStereo.Clar.Torus
