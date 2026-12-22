import TetraStereo.Gaussian.HatArithmeticBits
import TetraStereo.Gaussian.HatArithmeticFinite

/-!
# Graviterra — exact length of the kernel of a finite scalar

For a scalar on a free dyadic alphabet, its kernel occupies the fraction
v/N of the total length. The complementary power gives the matching
lower bound for the finite torsion estimate.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] {N : ℕ}

lemma scalar_kernel (hN : Killed N A) (a : ℤ) :
    (a : AddMonoid.End A).ker = (scale A (bits N a)).ker := by
  ext x
  change a • x = 0 ↔ ((2:ℕ)^bits N a) • x = 0
  have he (i : ℕ) : ((2:ℕ)^i) • x = ((2:ℤ)^i) • x := by
    rw [← natCast_zsmul x,Nat.cast_pow,Nat.cast_ofNat]
  rw [he]
  constructor
  · intro ha
    obtain ⟨y,z,h⟩ := bits_bezout N a
    rw [h,add_smul,mul_comm a,mul_smul,ha,smul_zero,zero_add,mul_comm,mul_smul,
      ← he,hN,smul_zero]
  intro hx
  obtain ⟨b,hb⟩ := bits_dvd N a
  rw [hb,mul_comm,mul_smul,hx,smul_zero]

variable [Finite A] [Nontrivial A]

theorem Free.scale_exact (f : Free N A) {j : ℕ} (hj : j ≤ N) :
    (N:ℝ) * size A (scale A j).ker = j := by
  have h : (scale A j).range ≤ (scale A (N-j)).ker := by
    rintro _ ⟨x,rfl⟩
    rw [AddMonoidHom.mem_ker,scale_apply,scale_apply,← mul_smul,← pow_add,
      Nat.sub_add_cancel hj,f.killed]
  have h₁ : size A (scale A j).range ≤ size A (scale A (N-j)).ker :=
    size_le A (Nat.card_le_card_of_injective _ (Set.inclusion_injective
      (show ((scale A j).range : Set A) ⊆ (scale A (N-j)).ker from h)))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg N)).trans (f.scale_size (N-j))
  rw [Nat.cast_sub hj] at h₂
  have h₃ := size_map A (scale A j)
  rw [size_self] at h₃
  refine le_antisymm (f.scale_size _) ?_
  linarith only [h₂,congrArg (fun z => (N:ℝ) * z) h₃]

def truncated (N : ℕ) (a : ℤ) := (bits N a : ℝ) / N

theorem Free.scalar_exact (f : Free N A) (hn : 0 < N) (a : ℤ) :
    size A (a : AddMonoid.End A).ker = truncated N a := by
  rw [scalar_kernel f.killed]
  unfold truncated
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'),mul_comm]
  exact f.scale_exact (bits_le _ _)

theorem truncated_mul (hn : 0 < N) (a b : ℤ) :
    truncated N (a*b) = min 1 (truncated N a + truncated N b) := by
  unfold truncated
  rw [bits_mul,Nat.cast_min,Nat.cast_add,← min_div_div_right (Nat.cast_nonneg N),
    div_self (Nat.cast_ne_zero.mpr hn.ne'),add_div]

theorem truncated_add (N : ℕ) (a b : ℤ) :
    min (truncated N a) (truncated N b) ≤ truncated N (a+b) := by
  unfold truncated
  rw [min_div_div_right (Nat.cast_nonneg N),← Nat.cast_min]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bits_add N a b)) (Nat.cast_nonneg _)

#print axioms scalar_kernel
#print axioms Free.scale_exact
#print axioms Free.scalar_exact
#print axioms truncated_mul
#print axioms truncated_add

end Graviterra.Hat.Arithmetic
