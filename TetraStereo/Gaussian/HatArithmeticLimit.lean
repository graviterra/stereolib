import TetraStereo.Gaussian.HatArithmeticMean
import TetraStereo.Gaussian.HatArithmeticGraph
import TetraStereo.Gaussian.HatOperatorRank

/-!
# Graviterra — the scalar test survives the arithmetic limit

Choose the best scalar and a witnessing commutator independently at
each depth. The additive error vanishes when depths tend to infinity,
without a lower growth assumption on the free module ranks.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Set Filter Function
open scoped Topology

variable {A : Type} [AddCommGroup A] [Fintype A] [Nontrivial A] {n : ℕ}

def excess (A : Type) (n : ℕ) : ℝ := Real.log ((n:ℝ)+1) / Real.log (Nat.card A)

theorem alphabet_bound (f : Free n A) : (n:ℝ) * Real.log 2 ≤ Real.log (Nat.card A) := by
  obtain ⟨I,_,⟨e⟩⟩ := f
  have hI : Nonempty I := by
    by_contra! h
    obtain ⟨x,y,hne⟩ := exists_pair_ne A
    exact hne (e.injective (funext fun i => isEmptyElim i))
  let g : RingAt n → A := fun a => e.symm (fun _ => a)
  have hg : Injective g := fun _ _ he => congrFun (e.symm.injective he) hI.some
  have hc := Nat.card_le_card_of_injective _ hg
  rw [Nat.card_zmod] at hc
  have ht : (2:ℝ)^n ≤ Nat.card A := by exact_mod_cast hc
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) ht

theorem finite_estimate (f : Free n A) (B : AddMonoid.End A) :
    ∃ (a : ℤ) (C : AddMonoid.End A),
      size A (B - (a : AddMonoid.End A)).range ≤ size A (comm B C).range + excess A n := by
  letI := finite_ends A
  letI := Fintype.ofFinite (AddMonoid.End A)
  obtain ⟨a,ha⟩ := best_exists B
  obtain ⟨C,hC⟩ := witness f B ha
  refine ⟨a,C,?_⟩
  unfold size excess
  rw [← add_div,add_comm (Real.log _),← Real.log_mul (by positivity)
    (show (Nat.card (comm B C).range : ℝ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')]
  apply div_le_div_of_nonneg_right _ (log_pos A).le
  apply Real.log_le_log
  · exact_mod_cast Nat.card_pos
  unfold discrepancy at hC
  exact_mod_cast hC

variable {S : System} {N : ℕ → ℕ}

theorem excess_limit (d : Dyadic S N) (hn : Tendsto N (along S) atTop) :
    Tendsto (fun i => excess (S.V i) (N i)) (along S) (𝓝 0) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : Tendsto (fun i => (N i : ℝ)+1) (along S) atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have ht : Tendsto (fun i => Real.log ((N i : ℝ)+1) / ((N i : ℝ) * Real.log 2))
      (along S) (𝓝 0) := by
    apply ((Real.tendsto_pow_log_div_mul_add_atTop (Real.log 2) (-Real.log 2) 1
      h2.ne').comp hN).congr
    intro i
    simp only [comp_apply,pow_one,mul_add,mul_one,add_neg_cancel_right]
    rw [mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro i
    exact div_nonneg (Real.log_nonneg (by simp)) (log_pos _).le
  intro i
  have hi : 0 < (N i:ℝ) := by exact_mod_cast d.pos i
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by simp)) (mul_pos hi h2)
    (alphabet_bound (d.free i))

def imageRank (F : Space S → Space S) := weight (range F)

theorem limit_estimate (d : Dyadic S N) (hn : Tendsto N (along S) atTop) (B : Operators S) :
    ∃ (a : ℕ → ℤ) (C : Operators S),
      imageRank (liftEnd S B - scalarSeq S a) ≤
        imageRank (comm (liftEnd S B) (liftEnd S C)) := by
  choose a C h using fun i => finite_estimate (d.free i) (B i)
  let b : Operators S := fun i => (a i : AddMonoid.End (S.V i))
  have he := le_of_tendsto_of_tendsto' (image_limit S (B-b))
    ((image_limit S (B*C-C*B)).add (excess_limit d hn)) h
  rw [add_zero,map_sub,map_sub,map_mul,map_mul] at he
  exact ⟨a,C,he⟩

theorem integral_scalar (d : Dyadic S N) (hn : Tendsto N (along S) atTop) (B : Operators S)
    (hb : ∀ C : Operators S, liftEnd S B * liftEnd S C = liftEnd S C * liftEnd S B) :
    ∃ a : ℕ → ℤ, liftEnd S B = scalarSeq S a := by
  choose a C h using fun i => finite_estimate (d.free i) (B i)
  have he : liftEnd S (B*C-C*B) = 0 := by rw [map_sub,map_mul,map_mul,hb,sub_self]
  have ht := ((liftEnd_zero_iff S _).mp he).add (excess_limit d hn)
  rw [zero_add] at ht
  refine ⟨a,(liftEnd_eq_iff S B (fun i => (a i : AddMonoid.End (S.V i)))).mpr ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => size_nonneg _ _) h

#print axioms finite_estimate
#print axioms excess_limit
#print axioms limit_estimate
#print axioms integral_scalar

end Graviterra.Hat.Arithmetic
