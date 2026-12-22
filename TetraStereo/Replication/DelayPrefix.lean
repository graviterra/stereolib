import TetraStereo.Replication.GraphTables
import TetraStereo.Replication.DelayPrefixCap
import TetraStereo.Replication.DelayRace

/-!
# Response lengths against sets of opponents

For each set of opponents, choose as few positions as possible to beat
the losses from all their positive positions. For an added opponent,
the two resulting choices together still beat the previous losses on
both rows. Capping and rescaling turns those losses into integer
thresholds for the two-row selection argument.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

private theorem prefix_nonpos {J : Type*} (g : J → ℝ) (c : ℝ) (hc : 0 < c)
    (V : Finset J) (h : (∑ w ∈ V, g w) ≤ 0) :
    (∑ w ∈ V, min 1 (g w / c)) ≤ 0 := by
  calc
    _ ≤ ∑ w ∈ V, g w / c := sum_le_sum fun _ _ => min_le_right _ _
    _ = (∑ w ∈ V, g w) / c := by simp only [div_eq_mul_inv,sum_mul]
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hc.le

variable {I J : Type*} [Fintype J]

theorem prefix_block (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (i k : I) (e : i ≠ k) (V : Finset J) (h : V.card ≤ G.q i k + 1) :
    (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0 := by
  classical
  let v := fun w => if w ∈ V then 1 else (0:ℕ)
  have he : univ.filter (fun w => w ∈ V) = V := by ext; simp
  have hc : (∑ w, v w) = V.card := by
    unfold v
    rw [← sum_filter,he]
    simp
  have ht (r : I) : (∑ w, g r w * (v w:ℝ)) = ∑ w ∈ V, g r w := by
    simp only [v,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,he]
  simpa only [ht] using hg.block i k e v (hc.trans_le h)

variable [Fintype I] [DecidableEq I]

theorem prefix_rows (G : Graph I) (g : I → J → ℝ) (hg : Legal G g) (hw : ∀ i, 0 < ∑ j, g i j) :
    ∃ F : I → Finset I → ℕ, (∀ i S, 0 < F i S) ∧ (∀ i, F i ∅ = 1) ∧
      (∀ i, Monotone (F i)) ∧ (∑ i, F i univ) ≤ Fintype.card J ∧
      (∑ i, (univ.filter fun w => 0 < g i w).card) ≤ Fintype.card J ∧
      (∀ i, F i univ ≤ (univ.filter fun w => 0 < g i w).card) ∧
      ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
        G.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S := by
  classical
  let P := fun i => univ.filter fun w => 0 < g i w
  have hp {i w} : w ∈ P i ↔ 0 < g i w := by simp [P]
  have partition : ∑ i, (P i).card ≤ Fintype.card J := by
    simp only [card_eq_sum_ones, P, sum_filter]
    rw [sum_comm, ← card_univ, card_eq_sum_ones]
    apply sum_le_sum
    intro w _
    by_cases h : ∃ i, 0 < g i w
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i, if_pos hi]
      · intro k _ hk
        exact if_neg fun h => hk (hg.single _ _ _ h hi)
      · simp
    · push Not at h
      simp [not_lt.mpr (h _)]
  let loss := fun i k => if i = k then 0 else -(∑ w ∈ P k, g i w)
  have neg {i k : I} (e : i ≠ k) {w : J} (h : w ∈ P k) : g i w ≤ 0 :=
    le_of_not_gt fun u => e (hg.single _ _ _ u (hp.mp h))
  have nn (i k) : 0 ≤ loss i k := by
    unfold loss
    split
    · exact le_rfl
    · rename_i e
      exact neg_nonneg.mpr (sum_nonpos fun _ hw => neg e hw)
  have more (i) : (∑ k, loss i k) < ∑ w ∈ P i, g i w := by
    have h : (∑ w, g i w) ≤ ∑ k, ∑ w ∈ P k, g i w := by
      simp only [P,sum_filter]
      rw [sum_comm (s := (univ : Finset I))]
      apply sum_le_sum
      intro w _
      by_cases h : ∃ k, 0 < g k w
      · obtain ⟨k,hk⟩ := h
        rw [sum_eq_single k, if_pos hk]
        · intro j _ hj
          exact if_neg fun t => hj (hg.single _ _ _ t hk)
        · simp
      · push Not at h
        simpa [not_lt.mpr (h _)] using h i
    rw [← add_sum_erase univ (fun k => loss i k) (mem_univ i)]
    rw [← add_sum_erase univ (fun k => ∑ w ∈ P k, g i w) (mem_univ i)] at h
    have z : ∑ k ∈ univ.erase i, loss i k = -(∑ k ∈ univ.erase i, ∑ w ∈ P k, g i w) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun k hk => if_neg (mem_erase.mp hk).1.symm
    rw [z,show loss i i = 0 by simp [loss]]
    linarith [hw i]
  let D := fun i (S : Finset I) => ∑ k ∈ S, loss i k
  have mono (i) : Monotone (D i) :=
    fun _ _ h => sum_le_sum_of_subset_of_nonneg h fun k _ _ => nn i k
  have pick (i : I) (S : Finset I) : ∃ u : Finset J, u ⊆ P i ∧ D i S < ∑ w ∈ u, g i w ∧
      ∀ v ⊆ P i, v.card < u.card → ∑ w ∈ v, g i w ≤ D i S := by
    let s := (P i).powerset.filter fun v => D i S < ∑ w ∈ v, g i w
    have h : P i ∈ s := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      (mono i (subset_univ S)).trans_lt (more i)⟩
    obtain ⟨u,hu,mi⟩ := exists_min_image s Finset.card ⟨_,h⟩
    refine ⟨u,mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
    intro v hv lt
    exact le_of_not_gt fun z => lt.not_ge (mi v (mem_filter.mpr ⟨mem_powerset.mpr hv,z⟩))
  choose U sub large small using pick
  have pos (i S) : 0 < (U i S).card := by
    have z : 0 < ∑ w ∈ U i S, g i w :=
      (sum_nonneg fun k _ => nn i k).trans_lt (large i S)
    by_contra! e
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero e),sum_empty] at z
    exact lt_irrefl _ z
  refine ⟨fun i S => (U i S).card,pos,?_,?_,?_,partition,fun i => card_le_card (sub i univ),?_⟩
  · intro i
    apply le_antisymm _ (pos i ∅)
    by_contra! lt
    obtain ⟨w,hw⟩ := card_pos.mp (pos i ∅)
    have z := small i ∅ {w} (singleton_subset_iff.mpr (sub i ∅ hw)) (by simpa using lt)
    exact (hp.mp (sub i ∅ hw)).not_ge (by simpa [D] using z)
  · intro i S T h
    exact le_of_not_gt fun lt => ((mono i h).trans_lt (large i T)).not_ge
      (small i S _ (sub i T) lt)
  · exact (sum_le_sum fun i _ => card_le_card (sub i univ)).trans partition
  have any_small (i S) (V : Finset J) (lt : V.card < (U i S).card) : ∑ w ∈ V, g i w ≤ D i S := by
    let R := V.filter fun w => 0 < g i w
    have h : R ⊆ P i := fun w hv => hp.mpr (mem_filter.mp hv).2
    refine le_trans ?_ (small i S R h ((card_filter_le _ _).trans_lt lt))
    unfold R
    rw [sum_filter]
    apply sum_le_sum
    intro w _
    split
    · exact le_rfl
    · exact le_of_not_gt (by assumption)
  have disj {i k : I} (e : i ≠ k) (S T) : Disjoint (U i S) (U k T) :=
    disjoint_left.mpr fun w h1 h2 =>
      e (hg.single _ _ w (hp.mp (sub i S h1)) (hp.mp (sub k T h2)))
  have wins {i k : I} (e : i ≠ k) (S T : Finset I) (out : k ∉ S) :
      D i S < ∑ w ∈ U i (insert k S) ∪ U k T, g i w := by
    rw [sum_union (disj e _ _)]
    have n : ∑ w ∈ P k \ U k T, g i w ≤ 0 :=
      sum_nonpos fun _ hw => neg e (mem_sdiff.mp hw).1
    have eq := sum_sdiff (f := g i) (sub k T)
    have a := large i (insert k S)
    unfold D at a ⊢
    rw [sum_insert out,show loss i k = -(∑ w ∈ P k, g i w) from if_neg e] at a
    linarith
  intro i k e S T hs ht
  let X := U i (insert k S)
  let Y := U k (insert i T)
  obtain ⟨c,hc,_,bc⟩ := prefix_cap (g i) (X ∪ Y) _ _ (pos i S)
    (wins e S (insert i T) hs) (fun V _ => any_small i S V)
  obtain ⟨d,hd,_,bd⟩ := prefix_cap (g k) (X ∪ Y) _ _ (pos k T)
    (by rw [union_comm]; exact wins e.symm T (insert k S) ht) (fun V _ => any_small k T V)
  refine delay_race X Y (fun w => min 1 (g i w / c)) (fun w => min 1 (g k w / d))
    _ _ _ (pos i S) (pos k T) (disj e _ _) ?_ ?_ bc bd ?_
  · exact fun _ h => ⟨min_le_left _ _,(min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (neg e.symm (sub _ _ h)) hd.le)⟩
  · exact fun _ h => ⟨min_le_left _ _,(min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (neg e (sub _ _ h)) hc.le)⟩
  · intro V _ h
    exact (prefix_block G g hg i k e V h).imp
      (prefix_nonpos _ _ hc V) (prefix_nonpos _ _ hd V)

theorem prefix_law (G : Graph I) (g : I → J → ℝ) (hg : Legal G g) (hw : ∀ i, 0 < ∑ j, g i j) :
    ∃ F : I → Finset I → ℕ, (∀ i S, 0 < F i S) ∧ (∀ i, F i ∅ = 1) ∧
      (∀ i, Monotone (F i)) ∧ (∑ i, F i univ) ≤ Fintype.card J ∧
      ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
        G.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S := by
  obtain ⟨F,p,b,m,n,_,_,l⟩ := prefix_rows G g hg hw
  exact ⟨F,p,b,m,n,l⟩

#print axioms prefix_block
#print axioms prefix_rows
#print axioms prefix_law
end Replication.GraphMargin
