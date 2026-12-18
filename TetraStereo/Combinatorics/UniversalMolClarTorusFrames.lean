import TetraStereo.Combinatorics.UniversalMolClarTorusFourier
import TetraStereo.Combinatorics.UniversalMolClarTorusWalsh

/-! # Orthogonality within one probability table

Orthogonal families have at most as many members as active labels.
At equality the prescribed weights must be uniform, and the converse
uses the Fourier phases. A larger coefficient also gives a direct
upper bound for any smaller family.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open scoped Matrix ComplexOrder

variable {h n k : ℕ} {w : Label h → ℂ}

def Compatible (w : Label h → ℂ) (f : Fin k → State h → ℂ) :=
  (∀ i, Support.Invariant (f i) ∧ SameZ (vector (superpose w)) (vector (f i))) ∧
  ∀ i j, form (f i) (f j) eye = if i = j then 1 else 0

def UniformOn (w : Label h → ℂ) :=
  ∀ s : Active w, (count w : ℝ) * Complex.normSq (w s.val) = 1

theorem coordinates {f : Fin k → State h → ℂ} (m : Compatible w f) :
    ∃ A : Matrix (Active w) (Fin k) ℂ, Aᴴ * A = 1 ∧
      ∀ s : Active w, (A * Aᴴ) s s = ((k:ℝ) * Complex.normSq (w s.val) : ℝ) := by
  choose c d e using fun i => pure_table.mp (m.1 i)
  let A : Matrix (Active w) (Fin k) ℂ := Matrix.of fun s i => c i s.val
  refine ⟨A,?_,?_⟩
  · ext i j
    have b := m.2 i j
    rw [e,e,inner,form_eye,← Fintype.sum_subtype_add_sum_subtype (fun s => w s ≠ 0)] at b
    have z : (∑ s : {s : Label h // ¬w s ≠ 0}, conj (c i s.val) * c j s.val) = 0 := by
      apply sum_eq_zero
      intro s _
      have t : c j s.val = 0 := Complex.normSq_eq_zero.mp
        ((d j _).trans (Complex.normSq_eq_zero.mpr (not_ne_iff.mp s.property)))
      rw [t,mul_zero]
    rw [z,add_zero] at b
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact b
  intro s
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,A,Matrix.of_apply,
    Complex.mul_conj,d _ _,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_natCast]

theorem frame_bound {f : Fin k → State h → ℂ} (m : Compatible w f) : k ≤ count w := by
  obtain ⟨A,a,_⟩ := coordinates m
  have t := (Matrix.rank_mul_le_left Aᴴ A).trans (Matrix.rank_le_card_width Aᴴ)
  rwa [a,Matrix.rank_one,Fintype.card_fin] at t

theorem weight_bound {f : Fin k → State h → ℂ} (m : Compatible w f) (s : Active w) :
    (k:ℝ) * Complex.normSq (w s.val) ≤ 1 := by
  obtain ⟨A,a,b⟩ := coordinates m
  have p : (1 - A * Aᴴ).PosSemidef := by
    have y := Matrix.posSemidef_self_mul_conjTranspose (1 - A * Aᴴ)
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,a,
      Matrix.one_mul,sub_self,sub_zero] at y
    exact y
  have q := p.diag_nonneg (i := s)
  rw [Matrix.sub_apply,Matrix.one_apply_eq,b,sub_nonneg,← Complex.ofReal_one,Complex.real_le_real] at q
  exact q

theorem frame_uniform {f : Fin (count w) → State h → ℂ} (m : Compatible w f) :
    UniformOn w := by
  obtain ⟨A,a,b⟩ := coordinates m
  have y := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFin (Active w)).symm).mp a
  intro s
  have k := b s
  rw [y,Matrix.one_apply_eq,eq_comm,Complex.ofReal_eq_one] at k
  exact k

theorem fourier_frame (e : Fin n ≃ Active w) (p : UniformOn w) :
    Compatible w (fun i => superpose (harmonic e i)) := by
  refine ⟨fun i => pure_table.mpr ⟨_,harmonic_moduli e i,rfl⟩,?_⟩
  intro i j
  rw [inner,form_eye,sum_active e]
  · have y : count w = n := (Fintype.card_congr e.symm).trans (Fintype.card_fin n)
    have nz : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.isLt;omega)
    have term (k : Fin n) :
        conj (harmonic e i (e k).val) * harmonic e j (e k).val =
        (n:ℂ)⁻¹ * (conj (cyclePhase i ^ k.val) * cyclePhase j ^ k.val) := by
      have b := congrArg Complex.ofReal (p (e k))
      rw [y,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one] at b
      rw [harmonic_entry,harmonic_entry,map_mul,mul_mul_mul_comm,
        ← Complex.normSq_eq_conj_mul_self,← inv_eq_of_mul_eq_one_right b]
    simp only [term,← mul_sum,phase_sum]
    split <;> simp [nz]
  intro s z
  simp [harmonic,z]

theorem full_frame (w : Label h → ℂ) :
    (∃ f : Fin (count w) → State h → ℂ, Compatible w f) ↔ UniformOn w :=
  ⟨fun ⟨_,m⟩ => frame_uniform m,fun u =>
    ⟨_,fourier_frame (Fintype.equivFin (Active w)).symm u⟩⟩

assert_kernel_only frame_bound
assert_kernel_only weight_bound
assert_kernel_only full_frame
end
end TetraStereo.Clar.Torus
