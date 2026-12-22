import TetraStereo.Gaussian.HatLength
import TetraStereo.Gaussian.ShearStrip

/-!
# Graviterra — summing coordinate budgets over independent frame components

Cardinal bounds on sets of words translate exactly to normalized logarithmic
lengths in the original module product. This calculation applies to an arbitrary
finite number of frame components with unrelated bases and unrelated scores.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Topology Hat

variable {I E J : Type} [Fintype I] [Nonempty I] [Fintype J] {N m : ℕ}

/-- Recording selected coordinates of one copy costs their relative count
divided by the total number of frame components. -/
theorem size_coordinates (hE : Nat.card E = 2 ^ (N * 8^m)) (hN : 0 < N)
    (B : Type) [Finite B] :
    size (I → E) (B → R N) =
      (Nat.card B : ℝ) / 8^m / Fintype.card I := by
  unfold size
  rw [Nat.card_fun, Nat.card_fun, hE, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := I)]
  push_cast
  simp only [Real.log_pow]
  push_cast
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hi : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  field_simp

/-- Assemble all components and tuple coordinates. -/
theorem size_records [Finite E] [Nontrivial E]
    (hE : Nat.card E = 2 ^ (N * 8^m)) (hN : 0 < N)
    (B : I → Type) [∀ i, Finite (B i)] {r : ℝ}
    (hb : ∀ i, (Nat.card (B i) : ℝ) / 8^m ≤ r) :
    size (I → E) (J → (i : I) → B i → R N) ≤ Fintype.card J * r := by
  rw [size_pi _ (fun _ : J => (i : I) → B i → R N)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [size_pi _ (fun i : I => B i → R N)]
  have hi : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ∑ _i : I, r / Fintype.card I := by
      apply Finset.sum_le_sum
      intro i _
      rw [size_coordinates hE hN]
      exact div_le_div_of_nonneg_right (hb i) hi.le
    _ = r := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hi.ne']

theorem relative_strip (s : Score) (hN : 0 < N) (t : ℝ) :
    (Nat.card (s.Band (2*N^4) N t) : ℝ) / 8^(2*N^4) ≤ 3 / N := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_div_iff₀ (by positivity) hn, mul_comm _ (N : ℝ)]
  exact_mod_cast s.strip hN t

/-- A version independent of the frame and tuple parameters. -/
theorem records_limit {E : ℕ → Type} [∀ n, Finite (E n)] [∀ n, Nontrivial (E n)]
    (hE : ∀ n, Nat.card (E n) = 2 ^ ((n+1) * 8^(2*(n+1)^4)))
    (s : ℕ → I → Score) (t : ℕ → I → ℝ) :
    Tendsto (fun n => size (I → E n)
      (J → (i : I) → (s n i).Band (2*(n+1)^4) (n+1) (t n i) → R (n+1)))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have upper : Tendsto (fun n : ℕ => (Fintype.card J : ℝ) * (3 / ((n+1:ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := (3:ℝ))).div_atTop hn).const_mul (Fintype.card J : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => size_nonneg _ _) (fun n => ?_)
  apply size_records (hE n) (Nat.succ_pos _)
  exact fun i => relative_strip _ (Nat.succ_pos _) _

#print axioms size_coordinates
#print axioms size_records
#print axioms records_limit

end Graviterra.Shear
end
