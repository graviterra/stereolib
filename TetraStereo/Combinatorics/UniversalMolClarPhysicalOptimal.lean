import TetraStereo.Combinatorics.UniversalMolClarPhysicalAtom

/-! # Sharp single-outcome bound over every two real axes

The comparison varies both measured sites, both normalized real
bras, and every label on every computational spectator. The optimum
is attained by one ordinary X/X outcome at a separating edge.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

def UnitBra (a : Bra) :=
  RealVec a ∧ Complex.normSq (a false) + Complex.normSq (a true) = 1

theorem unit_bra (a o : Bool) : UnitBra (bra a o) := by
  refine ⟨real_bra _ _,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_add,Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one,add_comm]
  simpa using orthogonal a o o

theorem UnitBra.bound {a : Bra} (h : UnitBra a) : ‖a false*a true‖ ≤ 1/2 := by
  rw [norm_mul]
  have k := h.2
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at k
  nlinarith [sq_nonneg (‖a false‖ - ‖a true‖)]

variable {I : Type*} [Fintype I] [DecidableEq I] {i j : Sites I} {a b : Bra}
  {v w : Bits I → ℂ}

theorem best_XX (h : i ≠ j) (z : Bits I) (u : UnitBra a) (t : UnitBra b)
    (bv : Balanced v) (bw : Balanced w) (same : SameZ (vector v) (vector w)) :
    ‖pairGap v w i j z a b‖ ≤ ‖pairGap v w i j z (bra true false) (bra true false)‖ := by
  have d : bra true false false * bra true false true = 1/2 := by norm_num [bra,Dimer.d_sq]
  rw [pair_gap h z u.1 t.1 bv bw same,
    pair_gap h z (real_bra _ _) (real_bra _ _) bv bw same,d,norm_mul,norm_mul,
    norm_mul ((1:ℂ)/2 * (1/2)),norm_mul ((1:ℂ)/2),norm_div,norm_one,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul u.bound t.bound (norm_nonneg _) (by norm_num)) (norm_nonneg _)

theorem power_norm (n : ℕ) : ‖(1:ℂ)/2^(n+2)‖ = 1/2^(n+2) := by
  rw [norm_div,norm_one,norm_pow,Complex.norm_ofNat]

theorem Ternary.bound {d z : ℂ} (h : Ternary d z) : ‖z‖ ≤ ‖d‖ := by
  rcases h with rfl|rfl|rfl <;> simp [norm_nonneg]

variable {E : I → I → Prop} {P Q R S : Matching.Drawing E}

theorem collision.pair_bound (f : collision P Q R S) (h : i ≠ j)
    (z : Bits I) (u : UnitBra a) (t : UnitBra b) :
    ‖pairGap (state P Q R S) (state R S P Q) i j z a b‖ ≤ 1/2^(Fintype.card I+2) := by
  apply (best_XX h z u t (balanced (drawn_state ..)) (balanced (drawn_state ..)) f.same).trans
  rw [f.pair_gap h z (real_bra _ _) (real_bra _ _),←power_norm]
  have p : (1:ℂ)/2^(Fintype.card I+2) = ((2:ℂ)^Fintype.card I)⁻¹/4 := by
    rw [pow_add,div_eq_mul_inv,mul_inv]
    ring
  rw [p]
  exact (scaled_ternary (f.coherence_value _ _) (x_cross _) (x_cross _)).bound

def contrasts (v w : Bits I → ℂ) : Set ℝ :=
  { d | ∃ i j z a b, i ≠ j ∧ UnitBra a ∧ UnitBra b ∧ ‖pairGap v w i j z a b‖ = d }

theorem collision.best (f : collision P Q R S) (ne : duo P Q ≠ duo R S) :
    IsGreatest (contrasts (state P Q R S) (state R S P Q)) (1/2^(Fintype.card I+2)) := by
  constructor
  · obtain ⟨a,z,n,e⟩ := f.attained ne
    obtain ⟨i,j,h,k⟩ := two_sites n z
    rw [gap,k] at e
    refine ⟨i,j,z,bra true (z i),bra true (z j),h,unit_bra ..,unit_bra ..,?_⟩
    rw [pairGap,e,power_norm]
  · rintro _ ⟨i,j,z,a,b,h,u,t,rfl⟩
    exact f.pair_bound h z u t

assert_kernel_only unit_bra
assert_kernel_only best_XX
assert_kernel_only collision.pair_bound
assert_kernel_only collision.best
end
end TetraStereo.Clar.Physical
