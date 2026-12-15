import TetraStereo.Combinatorics.UniversalBinarySparePlane

/-!
# Displacement above the spare-neighbor radius forces a bad star

The center and the selected neighbors move toward a weighted point by
half its displacement each. A small additional move of the center away
from the spare ray produces a mixed dependence in an open half-space.
The construction uses the original weights and needs no separation
assumption. Pair clearance additionally guarantees a distinct-site drawing.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonStrip Packing
open scoped InnerProductSpace
variable {I : Type} [Fintype I] {G : Net I} {p : I → V} {r : ℝ}

private theorem small_extension {m : V} (hm : ‖m‖ < r) (v : V) :
    ∃ t : ℝ, 0 < t ∧ ‖m + t • v‖ < r := by
  let t := (r-‖m‖)/(‖v‖+1)
  have hv : 0 < ‖v‖ + 1 := by positivity
  have pos : 0 < t := div_pos (sub_pos.mpr hm) hv
  refine ⟨t,pos,lt_of_le_of_lt (norm_add_le _ _) ?_⟩
  rw [norm_smul,Real.norm_of_nonneg pos.le]
  have eq : t*(‖v‖+1) = r-‖m‖ := div_mul_cancel₀ _ hv.ne'
  linarith only [pos,eq]

private theorem bad_at {q : I → V} {i k : I} {w : I → ℝ} {t : ℝ} {d : V}
    (ht : 0 < t) (ik : G.edge i k) (hw : Mix G i k w)
    (spare : ⟪d,q k-q i⟫_ℝ < 0)
    (side : ∀ j, w j ≠ 0 → ⟪d,q j-q i⟫_ℝ < 0)
    (balance : (1+t) • (∑ j, w j • (q j-q i)) - t • (q k-q i) = 0) :
    ¬ G.FreeStars q := by
  classical
  intro free
  let b (j : I) := (1+t)*w j - if j = k then t else 0
  have supported (j : I) (n : b j ≠ 0) : G.edge i j ∧ ⟪d,q j-q i⟫_ℝ < 0 := by
    by_cases jk : j = k
    · exact jk.symm ▸ And.intro ik spare
    have pos : w j ≠ 0 := fun z => n (by simp [b,z,jk])
    exact ⟨hw.2.2.1 j pos,side j pos⟩
  have eq : ∑ j, b j • (q j-q i) = 0 := by
    simp only [b,sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum]
    simpa [ite_smul] using balance
  have z := free i d b supported eq k
  simp [b,hw.2.2.2,ht.ne'] at z

theorem exists_bad_of_not_spare (ob : G.Obtuse p) (bad : ¬ Spare G p r) :
    ∃ e : I → V, (∀ i, ‖e i‖ ≤ r) ∧ ¬ G.FreeStars (p+e) := by
  classical
  unfold Spare at bad
  push Not at bad
  obtain ⟨i,k,ik,w,hw,small⟩ := bad
  let v (j : I) := p j-p i
  let s := v '' {j | w j ≠ 0}
  have used : ∃ j, w j ≠ 0 := by
    by_contra! h
    have := hw.2.1
    simp [h] at this
  obtain ⟨d,neg,plane⟩ : ∃ d : V, ⟪d,v k⟫_ℝ < 0 ∧ ∀ x ∈ s, ⟪d,x⟫_ℝ = ⟪d,d⟫_ℝ := by
    refine spare_plane ((Set.toFinite _).image v) ?_ ?_ ?_
    · obtain ⟨j,hj⟩ := used
      exact ⟨v j,j,hj,rfl⟩
    · rintro _ ⟨j,hj,rfl⟩ _ ⟨l,hl,rfl⟩ ne
      exact ob i j l (hw.2.2.1 j hj) (hw.2.2.1 l hl) (fun eq => ne (congrArg v eq))
    · rintro _ ⟨j,hj,rfl⟩
      exact ob i k j ik (hw.2.2.1 j hj) (fun eq => hj (eq ▸ hw.2.2.2))
  let y := ∑ j, w j • v j
  have read : ⟪d,y⟫_ℝ = ⟪d,d⟫_ℝ := by
    unfold y
    rw [inner_sum]
    calc
      _ = ∑ j, w j * ⟪d,d⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_smul_right]
        by_cases z : w j = 0
        · simp [z]
        rw [plane (v j) ⟨j,z,rfl⟩]
      _ = _ := by rw [← Finset.sum_mul,hw.2.1,one_mul]
  let m := (1/2:ℝ) • y
  have hm : ‖m‖ < r := by
    unfold m
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    change ‖y‖ < 2*r at small
    linarith
  obtain ⟨t,ht,hc⟩ := small_extension hm (m-v k)
  let c := m+t • (m-v k)
  have dm : ⟪d,m⟫_ℝ = (1/2:ℝ)*⟪d,d⟫_ℝ := by
    unfold m
    rw [real_inner_smul_right,read]
  have above : ⟪d,m⟫_ℝ < ⟪d,c⟫_ℝ := by
    unfold c
    rw [inner_add_right,real_inner_smul_right d _ t,inner_sub_right]
    have mpos : 0 ≤ ⟪d,m⟫_ℝ := by
      rw [dm]
      exact mul_nonneg (by norm_num) real_inner_self_nonneg
    exact lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr (neg.trans_le mpos)))
  let e (j : I) := if j = i then c else if j = k then 0 else -m
  have ki : k ≠ i := fun h => G.loopless i (h ▸ ik)
  have sk : (p+e) k - (p+e) i = v k - c := by simp [e,ki,v,sub_sub]
  have sj (j : I) (n : w j ≠ 0) : (p+e) j - (p+e) i = v j - m - c := by
    have ji : j ≠ i := fun h => G.loopless i (h ▸ hw.2.2.1 j n)
    have jk : j ≠ k := fun h => n (h.symm ▸ hw.2.2.2)
    simp [e,ji,jk,v]
    abel
  refine ⟨e,?_,bad_at (d:=d) ht ik hw ?_ ?_ ?_⟩
  · intro j
    unfold e
    split_ifs
    · exact hc.le
    · rw [norm_zero]; exact (norm_nonneg _).trans hm.le
    · rw [norm_neg]; exact hm.le
  · rw [sk,inner_sub_right]
    linarith only [dm,neg,above,real_inner_self_nonneg (x:=d)]
  · intro j n
    rw [sj j n,inner_sub_right,inner_sub_right,plane (v j) ⟨j,n,rfl⟩]
    linarith only [dm,above]
  · have h : ∑ j, w j • ((p+e) j - (p+e) i) = y - m - c := by
      calc
        _ = ∑ j, w j • (v j - m - c) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases n : w j = 0
          · simp [n]
          rw [sj j n]
        _ = _ := by
          simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw.2.1,one_smul,y]
    rw [h,sk]
    unfold c m
    module

assert_kernel_only exists_bad_of_not_spare
end TetraStereo.Combinatorics.Universal.Binary
