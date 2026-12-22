import TetraStereo.Gaussian.ScalarColumnRate

/-!
# Graviterra — exact calibration of every integer and fractional test

A single number between zero and one decides the outcome at every
length. Zero means that no old quotient predicts a nonzero input.
The test at the boundary still passes.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X U : Space S →+ Space S} {n : ℕ} {t : ℝ}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

include hd cl l hu hx keep

theorem calibrate (ht : t ∈ Icc (0:ℝ) 1) :
    Fractional D X n t ↔ ((n:ℝ)+1+t) * rate D X ≤ 1 := by
  rw [rate_iff hd hx (add_pos_of_pos_of_nonneg (by positivity : 0 < (n:ℝ)+1) ht.1)]
  constructor
  · intro h J _ R Z p
    exact fractional_suffices hd hx keep ht h p.relation p.zero p.vertical
  intro h J _ P hp
  obtain ⟨_,_,hT,hz,det,s,e⟩ := fractional_detects hd hx keep ht cl l hu hp
  exact e.trans (h ⟨hT,hz,det,s⟩)

theorem integer_rate : Density D X n ↔ ((n:ℝ)+1) * rate D X ≤ 1 := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have q := (fractional_iff hd hx keep ht cl l hu (n := n)).symm.trans
    (calibrate hd cl l hu hx keep ht)
  rw [add_zero] at q
  exact (predictions_iff hd cl l hx keep hu).trans q

theorem rate_zero : rate D X = 0 ↔ Avoids D X := by
  rw [← all_iff hd cl l hx keep]
  constructor
  · intro e n
    rw [integer_rate hd cl l hu hx keep,e,mul_zero]
    exact zero_le_one
  intro h
  by_contra ne
  have g := (rate_nonneg hd hx).lt_of_ne (Ne.symm ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / rate D X)
  have le := (integer_rate hd cl l hu hx keep).mp (h n)
  exact le.not_gt ((div_lt_iff₀ g).mp (hn.trans (lt_add_one _)))

theorem cutoff_rate {d : ℕ} (h : ∀ n, Density D X n ↔ n < d) :
    (d:ℝ) * rate D X ≤ 1 ∧ 1 < ((d:ℝ)+1) * rate D X := by
  have hd0 := (h 0).mp (one hd hx)
  refine ⟨?_,lt_of_not_ge fun le => (lt_irrefl d)
    ((h d).mp ((integer_rate hd cl l hu hx keep).mpr le))⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  rw [Nat.cast_succ]
  exact (integer_rate hd cl l hu hx keep).mp ((h n).mpr (Nat.lt_succ_self n))

#print axioms calibrate
#print axioms integer_rate
#print axioms rate_zero
#print axioms cutoff_rate

end Graviterra.ScalarIteration
end
