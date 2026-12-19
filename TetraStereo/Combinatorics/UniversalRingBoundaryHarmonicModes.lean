import TetraStereo.Combinatorics.UniversalRingBoundaryHarmonic
import TetraStereo.Combinatorics.BinaryMarginalParity

/-!
# Pairwise common reflections suffice across cyclic frequencies

Each frequency sees the same reflection index through a character χ.
A nonzero amplitude either admits no reflection or fixes a single
residue modulo the character order. Zero amplitudes impose no condition.
Hence the generalized Chinese remainder criterion of CyclicRegistration
converts pairwise consistency to one index for all modes. The diagonal
pairs count too, including for a one-mode system.
-/
noncomputable section
namespace TetraStereo.Combinatorics.RingBoundary.Harmonic

def Fits (χ z : ℂ) (k : ℕ) : Prop := χ^k * star z = z

def period (χ z : ℂ) : ℕ := if z = 0 then 1 else orderOf χ

variable {n : ℕ} {χ z : ℂ}

/-- Boundary in the two-dimensional measurement space of a single mode
means it admits at least one reflection of the full ring. -/
theorem mode_iff (hn : 0 < n) (hχ : χ^n = 1) (z : ℂ) :
    measure (orderOf χ) z ∈ frontier (Set.range (measure (orderOf χ))) ↔
      ∃ k : Fin n, Fits χ z k.val := by
  have hfin : IsOfFinOrder χ := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hχ⟩
  rw [boundary_indexed hfin.orderOf_pos (IsPrimitiveRoot.orderOf χ)]
  constructor
  · rintro ⟨k,e⟩
    exact ⟨⟨k.val,lt_of_lt_of_le k.isLt (Nat.le_of_dvd hn (orderOf_dvd_of_pow_eq_one hχ))⟩,e⟩
  · rintro ⟨k,e⟩
    refine ⟨⟨k.val % orderOf χ,Nat.mod_lt _ hfin.orderOf_pos⟩,?_⟩
    rw [Fin.val_mk, pow_mod_orderOf]
    exact e

theorem fits_iff (h : IsOfFinOrder χ) {r : ℕ} (hr : Fits χ z r) (k : ℕ) :
    Fits χ z k ↔ k ≡ r [MOD period χ z] := by
  by_cases hz : z = 0
  · simp [hz,Fits,period,Nat.modEq_one]
  rw [period, if_neg hz, ← h.pow_eq_pow_iff_modEq]
  unfold Fits at hr ⊢
  exact ⟨fun e => mul_right_cancel₀ (star_ne_zero.mpr hz) (e.trans hr.symm),
    fun eq => by rw [eq,hr]⟩

theorem period_dvd (hχ : χ^n = 1) (z : ℂ) : period χ z ∣ n := by
  by_cases hz : z = 0
  · simp [period,hz]
  rw [period,if_neg hz]
  exact orderOf_dvd_of_pow_eq_one hχ

variable {ι : Type*} [Fintype ι]

theorem pairwise_iff (hn : 0 < n) (χ z : ι → ℂ) (hχ : ∀ i, χ i ^ n = 1) :
    (∃ k : Fin n, ∀ i, Fits (χ i) (z i) k.val) ↔
      ∀ i j, ∃ k : Fin n, Fits (χ i) (z i) k.val ∧ Fits (χ j) (z j) k.val := by
  classical
  constructor
  · rintro ⟨k,h⟩ i j
    exact ⟨k,h i,h j⟩
  intro pairs
  have single (i : ι) : ∃ k : Fin n, Fits (χ i) (z i) k.val := by
    obtain ⟨k,h,_⟩ := pairs i i
    exact ⟨k,h⟩
  choose r hr using single
  let m := fun i => period (χ i) (z i)
  have hm (i : ι) : m i ∣ n := period_dvd (hχ i) _
  have pos (i : ι) : m i ≠ 0 := (Nat.pos_of_dvd_of_pos (hm i) hn).ne'
  have eq (i : ι) (k : ℕ) : Fits (χ i) (z i) k ↔ k ≡ (r i).val [MOD m i] :=
    fits_iff (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hχ i⟩) (hr i) k
  have all : ∃ k : ℕ, ∀ i ∈ (Finset.univ : Finset ι), k ≡ (r i).val [MOD m i] := by
    apply (CyclicRegistration.common_shift_iff_pairwise _ _ _ pos).mpr
    intro i _ j _
    obtain ⟨k,hi,hj⟩ := pairs i j
    exact (((eq i k.val).mp hi).of_dvd (Nat.gcd_dvd_left _ _)).symm.trans
      (((eq j k.val).mp hj).of_dvd (Nat.gcd_dvd_right _ _))
  obtain ⟨k,hk⟩ := all
  refine ⟨⟨k%n,Nat.mod_lt _ hn⟩,fun i => (eq i _).mpr ?_⟩
  exact ((Nat.mod_modEq k n).of_dvd (hm i)).trans (hk i (Finset.mem_univ _))

theorem frequencies_iff (hn : 0 < n) {ω : ℂ} (hω : ω^n = 1) (a : ι → ℕ) (z : ι → ℂ) :
    (∃ k : Fin n, ∀ i, ω^(a i*k.val) * star (z i) = z i) ↔
      ∀ i j, ∃ k : Fin n, ω^(a i*k.val) * star (z i) = z i ∧
        ω^(a j*k.val) * star (z j) = z j := by
  simp only [pow_mul]
  exact pairwise_iff hn (fun i => ω^a i) z
    (fun i => by rw [← pow_mul,Nat.mul_comm,pow_mul,hω,one_pow])

assert_kernel_only mode_iff
assert_kernel_only fits_iff
assert_kernel_only period_dvd
assert_kernel_only pairwise_iff
assert_kernel_only frequencies_iff

end TetraStereo.Combinatorics.RingBoundary.Harmonic

