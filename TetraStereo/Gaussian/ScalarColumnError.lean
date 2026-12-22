import TetraStereo.Gaussian.ScalarColumnCalibration

/-!
# Graviterra — prediction bounds apply to every projected experiment

Two useful choices are the least linear bound and the family of
finite-length affine bounds given by the degree law. Projection
does not double either error.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
  (i o : J → I) (k : K → I)

structure Bound (D : Old (Space S)) (X : Space S →+ Space S) (q a b : ℝ) : Prop where
  weight : 0 ≤ q
  slope : 0 ≤ a
  pred : ∀ {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)},
    QuotientTest D R Z → q * (rank (agreement R X) - rank Z) ≤
      a * (rank (start R) - rank Z) + Fintype.card J * b

theorem Controls.linear {a : ℝ} (h : Controls D X a) : Bound D X 1 a 0 := by
  refine ⟨zero_le_one,h.1,?_⟩
  intro J _ R Z p
  rw [one_mul,mul_zero,add_zero]
  exact h.2 p

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hu : Admissible D U) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  {q a b : ℝ}

include hd cl l hx keep

theorem affine (n : ℕ) : Bound D X ((n:ℝ)+1) 1 (potential D X n) := by
  refine ⟨by positivity,zero_le_one,?_⟩
  intro J _ R Z p
  rw [one_mul,add_comm (rank (start R) - rank Z)]
  exact sub_le_iff_le_add.mp (excess_bound hd cl l hx keep p.relation p.zero p.vertical n)

include hu
theorem Bound.kernel (h : Bound D X q a b) (hp : D.has P) :
    0 ≤ rank (part (residual i o X) P) - rank (part (residual i o U) P) ∧
    q * (rank (part (residual i o X) P) - rank (part (residual i o U) P)) ≤
      a * rank (select i '' P) + Fintype.card J * b := by
  obtain ⟨Z,hz,hr,det,f⟩ := quotient_formula i o hd l cl hu hp
  obtain ⟨sub,eq⟩ := f X hx keep
  rw [eq]
  refine ⟨sub_nonneg.mpr (mono (ranks S) (hd hz) (agreement_has (hd hr) hx) sub),?_⟩
  exact (h.pred ⟨hr,hz,det,includes_rect i o (hd hp)⟩).trans
    (add_le_add (mul_le_mul_of_nonneg_left (domain_budget i o (hd hp) (hd hz)) h.slope) le_rfl)

theorem Bound.score_bound (h : Bound D X q a b) (hp : D.has P) :
    q * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      a * rank (select i '' P) + Fintype.card J * b := by
  have hq : D.has (part (select k) P) :=
    D.cap hp (ScalarMatrixRules.map_preimage (select_has D k) (bot_has D))
  obtain ⟨u,v⟩ := Bound.kernel i o hd cl l hu hx keep h hp
  obtain ⟨w,z⟩ := Bound.kernel i o hd cl l hu hx keep h hq
  rw [projected i o k (hd hp) hx,projected i o k (hd hp) hu.graph] at u v
  have inc : rank (select i '' part (select k) P) ≤ rank (select i '' P) :=
    mono (ranks S) (image_has (select_has (ambient S).alg _) (hd hq))
      (image_has (select_has (ambient S).alg _) (hd hp)) (image_mono (fun _ t => t.1))
  have le := mul_le_mul_of_nonneg_left inc h.slope
  rw [← abs_of_nonneg h.weight,← abs_mul]
  exact abs_le.mpr ⟨by linarith only [mul_nonneg h.weight u,z,le],
    by linarith only [v,mul_nonneg h.weight w]⟩

def Accuracy (D : Old (Space S)) (X U : Space S →+ Space S) (a : ℝ) :=
  0 ≤ a ∧ ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)},
    D.has P → ∀ (i o : J → I) (k : K → I),
      |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤ a * rank (select i '' P)

theorem accuracy : Accuracy D X U (rate D X) := by
  refine ⟨rate_nonneg hd hx,?_⟩
  intro I J K _ _ _ P hp i o k
  simpa only [one_mul,mul_zero,add_zero] using Bound.score_bound i o k hd cl l hu hx keep
    (optimal hd hx).linear hp

theorem distribution_error (n : ℕ) (hp : D.has P) :
    ((n:ℝ)+1) * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) + Fintype.card J * (distribution hd cl l hx keep).transform n := by
  rw [representation]
  simpa only [one_mul] using Bound.score_bound i o k hd cl l hu hx keep
    (affine hd cl l hx keep n) hp

#print axioms affine
#print axioms Bound.kernel
#print axioms Bound.score_bound
#print axioms accuracy
#print axioms distribution_error

end Graviterra.ScalarIteration
end
