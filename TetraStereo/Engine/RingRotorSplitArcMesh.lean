import TetraStereo.Engine.RingRotorSplitArcLocal

/-! # Deterministic partitions and detection of crossings -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.Mesh

def node (s t : ℝ) (n i : ℕ) := s + (i:ℝ)*((t-s)/((n:ℝ)+1))

variable {s t : ℝ}
@[simp] lemma first (s t : ℝ) (n : ℕ) : node s t n 0 = s := by simp [node]
@[simp] lemma last (s t : ℝ) (n : ℕ) : node s t n (n+1) = t := by
  simp only [node,Nat.cast_add,Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity)]
  ring

lemma step (s t : ℝ) (n i : ℕ) :
    node s t n (i+1) - node s t n i = (t-s)/((n:ℝ)+1) := by
  simp only [node,Nat.cast_add,Nat.cast_one]
  ring

lemma mono (h : s < t) (n : ℕ) : StrictMono (node s t n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply sub_pos.mp
  rw [step]
  exact div_pos (sub_pos.mpr h) (by positivity)

lemma fine (s t : ℝ) : Tendsto (fun n : ℕ => (t-s)/((n:ℝ)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (fun n : ℕ => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) : (n:ℝ) ≤ n+1))
    tendsto_natCast_atTop_atTop)

lemma enters {y : ℝ} (hy : y ∈ Ioo s t) {U : Set ℝ} (hu : U ∈ 𝓝 y) :
    ∀ᶠ n in atTop, ∃ i ≤ n+1, node s t n i ∈ U := by
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  filter_upwards [(fine s t).eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hn
  have he : ∃ i, y < node s t n i := ⟨n+1, by simpa using hy.2⟩
  have hi := Nat.find_spec he
  have hj : Nat.find he ≤ n+1 := Nat.find_min' he (by simpa using hy.2)
  refine ⟨_,hj,hs ⟨ha.trans hi,?_⟩⟩
  have hz : Nat.find he ≠ 0 := by
    intro h
    rw [h,first] at hi
    exact lt_asymm hi hy.1
  have hu' := le_of_not_gt (Nat.find_min he (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos))
  have hf := step s t n (Nat.find he-1)
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.pos_of_ne_zero hz))] at hf
  linarith

def edges (f : ℝ → ℝ) (s t : ℝ) (n : ℕ) :=
  (Finset.range (n+1)).filter fun i => f (node s t n i) * f (node s t n (i+1)) < 0

private lemma adjacent {u : ℕ → ℝ} {i j : ℕ} (h : i ≤ j) (hn : ∀ r, u r ≠ 0)
    (hij : u i * u j < 0) : ∃ l, i ≤ l ∧ l < j ∧ u l * u (l+1) < 0 := by
  induction j, h using Nat.le_induction with
  | base => exact False.elim ((not_lt_of_ge (mul_self_nonneg _)) hij)
  | succ k hk ih =>
    by_cases he : u k * u (k+1) < 0
    · exact ⟨k,hk,Nat.lt_succ_self _,he⟩
    have hz : u i * u k < 0 := by
      have h0 := hn k
      rw [mul_neg_iff] at he hij ⊢
      rcases hij with ⟨a,b⟩|⟨a,b⟩ <;> rcases h0.lt_or_gt with h|h <;> grind
    obtain ⟨l,ha,hb,hc⟩ := ih hz
    exact ⟨l,ha,hb.trans (Nat.lt_succ_self _),hc⟩

def Both (f : ℝ → ℝ) := ∀ a b : ℝ, (∃ x ∈ Ioo a b, f x = 0) ↔
    ∃ y ∈ Ioo a b, ∃ z ∈ Ioo a b, f y < 0 ∧ 0 < f z

lemma detect {f : ℝ → ℝ} (hf : Continuous f) (hc : Both f) (h : s < t)
    (hn : ∀ n i, f (node s t n i) ≠ 0) {x : ℝ} (hx : x ∈ Ioo s t) (hz : f x = 0)
    {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∀ᶠ n in atTop, ∃ l ∈ edges f s t n, node s t n l ∈ U := by
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu (Ioo_mem_nhds hx.1 hx.2))
  obtain ⟨y,hy,z,hz',hy',hz''⟩ := (hc a b).mp ⟨x,hab,hz⟩
  have hyu := inter_mem (Ioo_mem_nhds hy.1 hy.2) ((hf.tendsto y).eventually (gt_mem_nhds hy'))
  have hzu := inter_mem (Ioo_mem_nhds hz'.1 hz'.2) ((hf.tendsto z).eventually (lt_mem_nhds hz''))
  filter_upwards [enters (hs hy).2 hyu,enters (hs hz').2 hzu] with n hi hj
  obtain ⟨i,hi,hi',hi''⟩ := hi
  obtain ⟨j,hj,hj',hj''⟩ := hj
  change f (node s t n i) < 0 at hi''
  change 0 < f (node s t n j) at hj''
  rcases le_total i j with he|he
  · obtain ⟨l,hl,hl',hl''⟩ := adjacent (u := fun k => f (node s t n k)) he (hn n)
      (mul_neg_of_neg_of_pos hi'' hj'')
    exact ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hl'.trans_le hj),hl''⟩,
      (hs ⟨hi'.1.trans_le ((mono h n).monotone hl), ((mono h n) hl').trans hj'.2⟩).1⟩
  · obtain ⟨l,hl,hl',hl''⟩ := adjacent (u := fun k => f (node s t n k)) he (hn n)
      (mul_neg_of_pos_of_neg hj'' hi'')
    exact ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hl'.trans_le hi),hl''⟩,
      (hs ⟨hj'.1.trans_le ((mono h n).monotone hl), ((mono h n) hl').trans hi'.2⟩).1⟩

assert_kernel_only detect
end TetraStereo.Engine.RingSaddle.Spectral.Mesh
