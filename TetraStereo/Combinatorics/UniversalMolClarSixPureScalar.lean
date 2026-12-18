import TetraStereo.Combinatorics.UniversalMolClarSixPureOnly

/-! # The exact weight-four scalar for the exceptional cluster -/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six Six.Pure Columns Matching MvPolynomial Quantum
open scoped Classical
noncomputable section

variable {r : ℕ} {a : Coeff G.edge} {b : Fin r → Coeff G.edge}
  {A : Ens (Bits Idx) r}

theorem conservation {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J]
    (s : J → Bool → D) (k : J → ℂ) : ∑ d, flux s k d = 0 := by
  unfold flux
  rw [sum_comm]
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,if_true,sub_self,sum_const_zero]

theorem Consistent.sum (h : Consistent a b) : gap a b P Q + gap a b P R = 0 := by
  have e : ∑ d, aggregate a b d = gap a b P Q + gap a b P R :=
    h.split (fun _ x => x) (fun _ => rfl)
  obtain ⟨c,t⟩ := h.supported
  rw [←e,t,conservation]

theorem Consistent.vanish (h : Consistent a b) (n : gap a b P R = 0) :
    ∀ x y, gap a b x y = 0 := by
  have e := h.sum
  rw [n,add_zero] at e
  intro x y
  by_contra z
  rcases h.only z with ⟨rfl,rfl|rfl⟩|⟨rfl|rfl,rfl⟩
  · exact z e
  · exact z n
  · exact z ((gap_swap _ _ _ _).trans e)
  exact z ((gap_swap _ _ _ _).trans n)

theorem combination_as_sum {I : Type*} [Fintype I] {E : I → I → Prop}
    (x : Double E → ℂ) (s : Fintype (Double E)) :
    Stripe.combination x = ∑ d ∈ @univ (Double E) s, C (x d) * column d := by
  unfold Stripe.combination
  apply sum_congr _ (fun _ _ => rfl)
  exact congrArg (@univ (Double E)) (Subsingleton.elim _ _)

theorem Consistent.image (h : Consistent a b) :
    Stripe.combination (aggregate a b) = C (gap a b P R) * (trade 5).contrast := by
  have d : Stripe.combination (aggregate a b) =
      C (gap a b P Q) * column (duo P Q) + C (gap a b P R) * column (duo P R) := by
    rw [combination_as_sum _ (inferInstance : Fintype Double50)]
    exact h.split (L := Poly (Sites Idx)) (fun d t => C t * column d) (fun _ => by simp)
  rw [d,eq_neg_of_add_eq_zero_left h.sum,map_neg,neg_mul,contrast,cluster_left,cluster_right,
    mul_sub,sub_eq_add_neg,add_comm]

theorem scalar (u : RealVec (Support.synthesize a)) (t : Uses A b)
    (z : SameZ (vector (Support.synthesize a)) A) :
    read (vector (Support.synthesize a)) (matrix (extraWord 7)) -
      read A (matrix (extraWord 7)) = ((2:ℂ)⁻¹)^23 * gap a b P R := by
  have h := of_z t u z
  obtain ⟨nd,x,y,_⟩ := spectator_spec 7
  have k := row_difference (invariant_of_drawn (Support.drawn_target a))
    (invariant_of_drawn (show Support.Drawn G.edge A from ⟨b,t⟩)) z
    cut_sites (by decide) nd x y
  have s : spectatorSign (spectators 7) = 1 := by
    change spectatorSign ([Sum.inr 0,Sum.inr 17] : List (Sites Idx)) = 1
    simp [spectatorSign,rightSide,polarity]
  have l : Six.difference (witnesses 5) (7 : Signs).val = 1 := by decide +kernel
  have f : (witnesses 5).count = 2 := by decide +kernel
  rw [portrait_difference t,h.image,row_mul,row_mul,trade_row,s,one_mul] at k
  rw [extraWord,←k,l,gain,f]
  norm_num [Idx]
  ring

assert_kernel_only Consistent.image
assert_kernel_only scalar
end
end TetraStereo.Clar.Patch50.Rigidity
