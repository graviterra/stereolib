import TetraStereo.Replication.GraphEdges
import Mathlib.Topology.Order.Compact

/-!
# Graph equations with distinct positive supplies

The two possible replacements of a mixed edge can have different
positive inhomogeneous terms. A joint invariant bounds the weighted
average of both iterations and yields simultaneous fixed points.
-/

noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I : Type*} [Fintype I] {x d e : I → ℝ} {L A B : I → I → ℝ} {p q : ℝ}

def supply (d : I → ℝ) (L : I → I → ℝ) (x : I → ℝ) (i : I) :=
  d i + ∑ j, L i j * x j

lemma supply_mono (d : I → ℝ) (h : ∀ i j, Cell (L i j) (L j i)) :
    Monotone (supply d L) := by
  intro a b hab i
  exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (h i j).nn)

lemma supply_below (h : ∀ i j, Cell (L i j) (L j i)) (hd : ∀ i, 0 < d i)
    (hx : 0 ≤ x) (hs : supply d L x ≤ x) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ supply d L y = y := by
  letI : Fact (0 ≤ x) := ⟨hx⟩
  let F : Set.Icc (0 : I → ℝ) x →o Set.Icc (0 : I → ℝ) x :=
    { toFun := fun z => ⟨supply d L z, fun i => add_nonneg (hd i).le
        (sum_nonneg fun j _ => mul_nonneg (h i j).nn (z.2.1 j)),
        (supply_mono d h z.2.2).trans hs⟩
      monotone' := fun _ _ hab => supply_mono d h hab }
  exact ⟨F.lfp, F.lfp.2.1, F.lfp.2.2, congrArg Subtype.val F.map_lfp⟩

/-- Obtain simultaneous fixed points without a separate spectral estimate. -/
theorem supply_fixed (hA : ∀ i j, Cell (A i j) (A j i))
    (hB : ∀ i j, Cell (B i j) (B j i)) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 ≤ x)
    (P : (I → ℝ) → (I → ℝ) → Prop) (hc : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2})
    (h0 : P 0 0)
    (hstep : ∀ y z, 0 ≤ y → 0 ≤ z → P y z →
      (∀ i, p * y i + q * z i ≤ (p+q) * x i) →
      P (supply d A y) (supply e B z) ∧ ∀ i, p * supply d A y i + q * supply e B z i ≤ (p+q) * x i) :
    ∃ y z, 0 ≤ y ∧ 0 ≤ z ∧ supply d A y = y ∧ supply e B z = z ∧ P y z ∧
      ∀ i, p * y i + q * z i ≤ (p+q) * x i := by
  let F := fun w : (I → ℝ) × (I → ℝ) => (supply d A w.1, supply e B w.2)
  have hF : Continuous F := by
    unfold F supply
    fun_prop
  let S := {w : (I → ℝ) × (I → ℝ) | 0 ≤ w ∧ w ≤ F w ∧ P w.1 w.2 ∧
    p • w.1 + q • w.2 ≤ (p+q) • x}
  have hclosed : IsClosed S := by
    have hmix : Continuous (fun w : (I → ℝ) × (I → ℝ) => p • w.1 + q • w.2) := by fun_prop
    exact (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id hF).inter
        (hc.inter (isClosed_le hmix continuous_const)))
  have hcompact : IsCompact S := by
    let upper := ((fun i => (p+q) * x i / p), (fun i => (p+q) * x i / q))
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc (a := 0) (b := upper)) hclosed
    rintro ⟨y,z⟩ ⟨hn,_,_,hb⟩
    have b (i : I) : p * y i + q * z i ≤ (p+q) * x i := hb i
    refine ⟨hn, ?_, ?_⟩
    · intro i
      exact (le_div_iff₀' hp).mpr ((le_add_of_nonneg_right
        (mul_nonneg hq.le (hn.2 i))).trans (b i))
    · intro i
      exact (le_div_iff₀' hq).mpr ((le_add_of_nonneg_left
        (mul_nonneg hp.le (hn.1 i))).trans (b i))
  have hem : S.Nonempty := by
    refine ⟨(0,0), le_rfl, ⟨?_,?_⟩, h0, ?_⟩
    · intro i
      change 0 ≤ supply d A 0 i
      simpa [supply] using (hd i).le
    · intro i
      change 0 ≤ supply e B 0 i
      simpa [supply] using (he i).le
    · intro i
      change p * 0 + q * 0 ≤ (p+q) * x i
      simpa using mul_nonneg (add_pos hp hq).le (hx i)
  let cost := fun w : (I → ℝ) × (I → ℝ) => (∑ i, w.1 i) + ∑ i, w.2 i
  have hcost : Continuous cost := by
    unfold cost
    fun_prop
  obtain ⟨⟨y,z⟩, ⟨hn,hm,hP,hb⟩, hmax⟩ := hcompact.exists_isMaxOn hem hcost.continuousOn
  obtain ⟨hP',hb'⟩ := hstep y z hn.1 hn.2 hP hb
  have hnext : (supply d A y,supply e B z) ∈ S :=
    ⟨hn.trans hm, ⟨supply_mono d hA hm.1, supply_mono e hB hm.2⟩, hP', hb'⟩
  have hle : (∑ i, supply d A y i) + ∑ i, supply e B z i ≤ (∑ i, y i) + ∑ i, z i := hmax hnext
  have hy (i : I) (_ : i ∈ univ) : y i ≤ supply d A y i := hm.1 i
  have hz (i : I) (_ : i ∈ univ) : z i ≤ supply e B z i := hm.2 i
  have ey := (sum_eq_sum_iff_of_le hy).mp (by linarith [sum_le_sum hy, sum_le_sum hz])
  have ez := (sum_eq_sum_iff_of_le hz).mp (by linarith [sum_le_sum hy, sum_le_sum hz])
  exact ⟨y,z,hn.1,hn.2,funext fun i => (ey i (mem_univ i)).symm,
    funext fun i => (ez i (mem_univ i)).symm,hP,hb⟩

/-- At least one of the two branches costs no more than the starting point. -/
theorem supply_bound (hA : ∀ i j, Cell (A i j) (A j i))
    (hB : ∀ i j, Cell (B i j) (B j i)) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 ≤ x)
    (P : (I → ℝ) → (I → ℝ) → Prop) (hc : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2})
    (h0 : P 0 0)
    (hstep : ∀ y z, 0 ≤ y → 0 ≤ z → P y z →
      (∀ i, p * y i + q * z i ≤ (p+q) * x i) →
      P (supply d A y) (supply e B z) ∧ ∀ i, p * supply d A y i + q * supply e B z i ≤ (p+q) * x i) :
    (∃ y, 0 ≤ y ∧ supply d A y = y ∧ ∑ i, y i ≤ ∑ i, x i) ∨
    (∃ z, 0 ≤ z ∧ supply e B z = z ∧ ∑ i, z i ≤ ∑ i, x i) := by
  obtain ⟨y,z,hy,hz,ey,ez,_,hb⟩ := supply_fixed hA hB hd he hp hq hx P hc h0 hstep
  by_cases h : ∑ i, y i ≤ ∑ i, x i
  · exact Or.inl ⟨y,hy,ey,h⟩
  refine Or.inr ⟨z,hz,ez,?_⟩
  by_contra! h'
  have hs := sum_le_sum (s := univ) fun i _ => hb i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  linarith [mul_lt_mul_of_pos_left (lt_of_not_ge h) hp, mul_lt_mul_of_pos_left h' hq]

#print axioms supply_below
#print axioms supply_fixed
#print axioms supply_bound
end Replication.GraphMargin
