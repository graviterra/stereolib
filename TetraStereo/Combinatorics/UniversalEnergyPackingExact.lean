import TetraStereo.Combinatorics.UniversalEnergyPackingReach
import TetraStereo.Combinatorics.UniversalEnergySharp
import TetraStereo.Combinatorics.UniversalEnergyDescent

/-!
# Sharpness at a reliable scale

For radius one, replace the integer row by its entire real interval
[0,2N−1]. There are still N packed points, since each half-open bin
of width two contains at most one. The interval is connected, and
N strict links suffice and are necessary for its endpoints. This
distinguishes the exact component test from arbitrary neighborhoods
of disconnected sets.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Metric

def sharpInterval (N : ℕ) : Set ℝ := Icc 0 (2*(N : ℝ)-1)

private theorem interval_bound (N n : ℕ) (h : Packing (sharpInterval N) 1 n) : n ≤ N := by
  obtain ⟨p,hp,hd⟩ := h
  have pos (i : Fin n) : 0 ≤ p i / 2 := div_nonneg (hp i).1 zero_le_two
  have size (i : Fin n) : ⌊p i / 2⌋₊ < N := by
    apply (Nat.floor_lt (pos i)).mpr
    linarith only [(hp i).2]
  let f : Fin n → Fin N := fun i => ⟨_,size i⟩
  have hinj : Function.Injective f := by
    intro i j heq
    have he : (⌊p i / 2⌋₊ : ℝ) = ⌊p j / 2⌋₊ :=
      congrArg (fun t : Fin N => (t.val : ℝ)) heq
    by_contra hne
    apply (hd i j hne).not_gt
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [he,Nat.floor_le (pos i),Nat.floor_le (pos j),
      Nat.lt_floor_add_one (p i / 2),Nat.lt_floor_add_one (p j / 2)]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

theorem sharpInterval_packing (N : ℕ) :
    Packing (sharpInterval N) 1 N ∧ ¬ Packing (sharpInterval N) 1 (N+1) := by
  obtain ⟨p,hp,hd⟩ := (integerRow_packing N).1
  refine ⟨⟨p,?_,hd⟩,fun h => Nat.not_succ_le_self N (interval_bound _ _ h)⟩
  intro i
  obtain ⟨j,hj⟩ := hp i
  change (j.val : ℝ) = p i at hj
  rw [← hj]
  have h : (j.val : ℝ) + 1 ≤ 2*(N : ℝ) := by
    exact_mod_cast (show j.val + 1 ≤ 2*N from j.isLt)
  exact ⟨Nat.cast_nonneg _,by linarith⟩

private theorem interval_pos {N : ℕ} (hN : 0 < N) : 0 ≤ 2*(N : ℝ)-1 := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  linarith

theorem sharpInterval_reliable {N : ℕ} (hN : 0 < N) : Reliable (sharpInterval N) 1 := by
  have dist_zero {w : ℝ} (hw : 0 ≤ w) : dist 0 w = w := by
    rw [dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg hw]
  have good : GoodBall (sharpInterval N) 0 (2*(N : ℝ)) := by
    refine ⟨⟨le_rfl,interval_pos hN⟩,by positivity,?_⟩
    intro w hw hpos _ hloc
    rw [dist_zero hw.1] at hpos
    change {z | dist 0 w ≤ dist 0 z} ∈ nhdsWithin w (sharpInterval N) at hloc
    obtain ⟨s,hs,hmin⟩ := Metric.mem_nhdsWithin_iff.mp hloc
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hs hpos)
    obtain ⟨hts,htw⟩ := lt_min_iff.mp ht'
    have hl : 0 ≤ w-t := sub_nonneg.mpr htw.le
    have hd : w-t ∈ ball w s := by
      rw [mem_ball',Real.dist_eq,sub_sub_cancel,abs_of_pos ht]
      exact hts
    have hm : dist 0 w ≤ dist 0 (w-t) :=
      hmin ⟨hd,hl,(sub_le_self _ ht.le).trans hw.2⟩
    rw [dist_zero hw.1,dist_zero hl] at hm
    exact (sub_lt_self _ ht).not_ge hm
  have small (u : ℝ) (hu : u ∈ sharpInterval N) : dist 0 u < 2*(N : ℝ) := by
    rw [dist_zero hu.1]
    linarith only [hu.2]
  exact fun u hu v hv _ => ⟨0,_,good,small u hu,small v hv⟩

theorem sharpInterval_centres {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (∃ p, Centres (sharpInterval N) 1 0 (2*(N : ℝ)-1) n p) ↔ N ≤ n := by
  constructor
  · rintro ⟨p,h0,hn,_,hd⟩
    have step (i : Fin (n+1)) : p i ≤ 2*(i.val : ℝ) := by
      induction i using Fin.induction with
      | zero => simp [h0]
      | succ i ih =>
        have h := hd i
        rw [dist_comm,Real.dist_eq,abs_lt] at h
        simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] at ih ⊢
        linarith only [ih,h.2]
    have h := step (Fin.last n)
    rw [hn,Fin.val_last] at h
    by_contra! hlt
    have h' : (n : ℝ) + 1 ≤ N := by exact_mod_cast (show n+1 ≤ N from hlt)
    linarith
  · intro h
    have hx : (0 : ℝ) ∈ sharpInterval N := ⟨le_rfl,interval_pos hN⟩
    have hy : 2*(N : ℝ)-1 ∈ connectedComponentIn (sharpInterval N) 0 := by
      rw [(show IsPreconnected (sharpInterval N) from isPreconnected_Icc).connectedComponentIn hx]
      exact ⟨interval_pos hN,le_rfl⟩
    exact connected_reach hx hy zero_lt_one fun hp =>
      Nat.not_succ_le_self n ((interval_bound N (n+1) hp).trans h)

/-- Every positive packing number occurs at a reliable scale with
shortest centre sequence of precisely that many links. -/
theorem connected_reach_sharp (N : ℕ) (hN : 0 < N) :
    ∃ (K : Set ℝ) (x y : ℝ), IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧ y ∈ K ∧
      Reliable K 1 ∧ Packing K 1 N ∧ ¬ Packing K 1 (N+1) ∧
      ∀ n : ℕ, (∃ p, Centres K 1 x y n p) ↔ N ≤ n :=
  ⟨sharpInterval N,0,2*(N : ℝ)-1,isCompact_Icc,isPreconnected_Icc,
    ⟨le_rfl,interval_pos hN⟩,⟨interval_pos hN,le_rfl⟩,sharpInterval_reliable hN,
    (sharpInterval_packing N).1,(sharpInterval_packing N).2,sharpInterval_centres hN⟩

assert_kernel_only sharpInterval_packing
assert_kernel_only sharpInterval_reliable
assert_kernel_only sharpInterval_centres
assert_kernel_only connected_reach_sharp

end TetraStereo.Combinatorics.Universal.Energy
