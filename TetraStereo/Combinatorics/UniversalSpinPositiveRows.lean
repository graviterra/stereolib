import TetraStereo.Combinatorics.UniversalSpinPositive
import TetraStereo.Combinatorics.UniversalSpinPositiveSyntax

/-!
# The finite nonnegative system and its meaning

Extending a coefficient vector by zeros does not change any of the
residuals. All feasible vectors return the same ground character.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Polynomial Module Module.End LinearMap

private theorem package {d : ℕ} {a : Fin d → ℝ} (hd : 0 < d) (ha : ∀ j, 0 ≤ a j)
    (h0 : ∀ j : Fin d, j.val = 0 → a j = 1) :
    ∃ p : ℝ[X], p.natDegree < d ∧ p.coeff 0 = 1 ∧ (∀ i, 0 ≤ p.coeff i) ∧
      ∀ j : Fin d, p.coeff j.val = a j := by
  let p := ∑ j : Fin d, monomial j.val (a j)
  have within (j : Fin d) : p.coeff j.val = a j := by
    simp only [p,finset_sum_coeff, coeff_monomial, Fin.val_inj]
    simp
  have outside (i : ℕ) (hi : d ≤ i) : p.coeff i = 0 := by
    simp only [p, finset_sum_coeff]
    exact Finset.sum_eq_zero fun j _ => by
      rw [coeff_monomial, if_neg (ne_of_lt (lt_of_lt_of_le j.isLt hi))]
  have base : p.coeff 0 = 1 := (within ⟨0,hd⟩).trans (h0 _ rfl)
  have ne : p ≠ 0 := by
    intro h
    simp [h] at base
  refine ⟨p,?_,base,?_,within⟩
  · by_contra! bad
    exact (leadingCoeff_ne_zero.mpr ne) (outside _ bad)
  intro i
  by_cases h : i < d
  · exact (ha ⟨i,h⟩).trans_eq (within ⟨i,h⟩).symm
  · rw [outside i (le_of_not_gt h)]

theorem residual_fin {d : ℕ} (m : ℕ → ℝ) (u : ℕ → ℂ)
    (hm : ∀ i, (m i : ℂ) = u i) {p : ℝ[X]} (deg : p.natDegree < d) (k : ℕ) :
    residual u (lift p) k =
      Complex.ofReal (∑ j : Fin d, p.coeff j.val * m (k + j.val)) := by
  let f := fun j (c : ℂ) => c * u (k + j)
  have hf (j : ℕ) : f j 0 = 0 := zero_mul _
  have hd : (lift p).natDegree < d := lt_of_le_of_lt natDegree_map_le deg
  have hr : residual u (lift p) k = (lift p).sum f :=
    ((lift p).sum_over_range hf).symm
  rw [hr, (lift p).sum_over_range' hf d hd, ← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [f, lift, coeff_map, Complex.ofReal_mul, hm]
  rfl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (T : Module.End ℂ V) (m : ℕ → ℝ) (hm : ∀ i, (m i : ℂ) = moments T i)

include hm in
theorem fits_iff (d : ℕ) (hd : finrank ℂ V = d) (a : Fin d → ℝ) :
    Fits d m a ↔ ∃ p, Selects T p ∧ ∀ j : Fin d, p.coeff j.val = a j := by
  have dot {p : ℝ[X]} (deg : p.natDegree < finrank ℂ V)
      (hc : ∀ j : Fin d, p.coeff j.val = a j) (k : ℕ) :
      residual (moments T) (lift p) k = Complex.ofReal (∑ j : Fin d, a j * m (k+j.val)) := by
    rw [residual_fin m _ hm (deg.trans_eq hd) k]
    simp only [hc]
  constructor
  · rintro ⟨hn,h0,mass,rows⟩
    have dp : 0 < d := by
      by_contra! h
      have em : IsEmpty (Fin d) := ⟨fun j => (Nat.not_lt_of_ge h) (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
      exact mass (Finset.sum_of_isEmpty _)
    obtain ⟨p,lg,base,pos,hc⟩ := package dp hn h0
    have deg : p.natDegree < finrank ℂ V := lg.trans_eq hd.symm
    refine ⟨p,⟨deg,base,pos,lt_of_le_of_lt natDegree_map_le deg,
      (lift_zero base).trans_ne one_ne_zero,?_,?_⟩,hc⟩
    · simpa only [dot deg hc, zero_add, Complex.ofReal_ne_zero] using mass
    intro i hi
    rw [dot deg hc, zero_mul, rows ⟨i,hi.trans_eq hd⟩, Complex.ofReal_zero]
  · rintro ⟨p,⟨deg,base,pos,_,_,mass,rows⟩,hc⟩
    refine ⟨fun j => (hc j) ▸ pos j.val, fun j hj => (hc j).symm.trans (hj ▸ base), ?_, ?_⟩
    · simpa only [dot deg hc, zero_add, Complex.ofReal_ne_zero] using mass
    intro i
    have h := rows i.val (i.isLt.trans_eq hd.symm)
    rw [dot deg hc, zero_mul, Complex.ofReal_eq_zero] at h
    exact h

include hm in
theorem ground_test {d : ℕ} (hd : finrank ℂ V = d) :
    (∃ a, Fits d m a) ↔ ∃ p, Selects T p := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨p,hp,_⟩ := (fits_iff T m hm d hd a).mp ha
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨fun j => p.coeff j.val, (fits_iff T m hm d hd _).mpr ⟨p,hp,fun _ => rfl⟩⟩

include hm in
/-- The second sequence can be twisted by any observable with real moments.
Its value is independent of the positive filter that passed. -/
theorem trace_test (h : T.IsSymmetric) {d : ℕ} (hd : finrank ℂ V = d)
    (U : Module.End ℂ V) (t : ℕ → ℝ) (ht : ∀ i, (t i : ℂ) = trace ℂ V (U * T ^ i))
    {a : Fin d → ℝ} (ha : Fits d m a) :
    Complex.ofReal (∑ j : Fin d, a j * t j.val) = reading T 0 U := by
  obtain ⟨p,⟨deg,base,_,adm⟩,hc⟩ := (fits_iff T m hm d hd a).mp ha
  rw [← filtered_eq T h adm U, filtered, lift_zero base, inv_one, one_mul,
    residual_fin t _ ht (deg.trans_eq hd)]
  simp only [hc,zero_add]

assert_kernel_only fits_iff
assert_kernel_only ground_test
assert_kernel_only trace_test

end TetraStereo.Combinatorics.SpinReturn.Positive
