import TetraStereo.Engine.RingRotorSplitMarkedPacket

/-! # Deterministic joint convergence, including the discrete root count -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology TopologicalSpace
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Response Classical
variable {b d : ℝ}

open Inverse Response.Clock

def sound (K : Curve) (l h : ℝ) : Prop :=
  (roots K l h).Finite ∧ roots K l h ⊆ Ioo l h ∧
    ∀ r ∈ roots K l h, 1/8 ≤ |deriv (slope K) r|

theorem ranked {K : Curve} {A : Finset ℝ} {R : A → ℝ} {up : ℝ → Bool}
    (hR : StrictMono R) (he : roots K b d = Set.range R)
    (hu : ∀ i : A, SignedRoot K (up i) (R i)) (L : ℝ) (k : ℕ) :
    entry K L d (pick b d (slope K) k) =
      if h : k < A.card then
        let i := A.orderIsoOfFin rfl ⟨k,h⟩
        (R i / L, if up i then 1 else -1)
      else (0,0) := by
  let e := A.orderIsoOfFin rfl
  have hr : roots K b d = Set.range (R ∘ e) := by rw [he,e.surjective.range_comp]
  rw [pick_exact (hR.comp e.strictMono) hr]
  split
  next h =>
    let i := e ⟨k,h⟩
    have hm : R i ∈ roots K b d := he.symm ▸ mem_range_self _
    change entry K L d (R i) = (R i/L, if up i then 1 else -1)
    rw [entry,if_pos hm.1.2]
    have hv := (hu i).2
    split <;> split <;> first | rfl | (split at hv <;> first | contradiction | linarith)
  next => simp [entry]

theorem packet_limit {a v : ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ} {L : ℕ → ℝ}
    {S : ℕ → ℕ → ℝ} (ha : 0 < a) (ht : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (A : Finset ℝ) (up : ℝ → Bool) (hl : b ≤ d)
    (ha' : ∀ z ∈ A, z ∈ Ioo b d ∧ SignedTurn f z (up z))
    (hq : ∀ z ∈ Icc b d, z ∉ A → SteadyAt f z) :
    (∀ᶠ n in atTop, sound (response ha S N n) (b*L n) (d*L n)) ∧
    Tendsto (fun n => packet (response ha S N n) (L n) b d) atTop (𝓝 (limiting A up)) := by
  obtain ⟨hw,R,hr,he⟩ := ordered_roots ha ht hf hN A up hl ha' hq
  constructor
  · filter_upwards [hw.count,he] with n hn hy
    refine ⟨hn.1,hn.2.2,?_⟩
    rw [hy.2.1]
    rintro _ ⟨i,rfl⟩
    have h := (hy.2.2 i).2
    split at h
    · exact h.trans (le_abs_self _)
    exact h.trans (neg_le_abs _)
  let F := fun n k => entry (response ha S N n) (L n) (d*L n)
    (pick (b*L n) (d*L n) (slope (response ha S N n)) k)
  have hc : Tendsto (fun n => countList (F n)) atTop (𝓝 A.card) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    symm
    apply countList_eq
    intro k
    dsimp only [F]
    rw [ranked hn.1 hn.2.1 hn.2.2]
    split <;> simp_all only [ne_eq,not_true_eq_false,iff_self]
    split <;> norm_num
  have hy : Tendsto F atTop (𝓝 (limiting A up).2.1) := by
    apply tendsto_pi_nhds.mpr
    intro k
    simp only [limiting]
    split
    next h =>
      let i := A.orderIsoOfFin rfl ⟨k,h⟩
      apply ((hr i).prodMk_nhds (tendsto_const_nhds (x := if up i then (1:ℝ) else -1))).congr'
      filter_upwards [he] with n hn
      simp only [F,ranked hn.1 hn.2.1 hn.2.2,dif_pos h]
      rfl
    next h =>
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp only [F,ranked hn.1 hn.2.1 hn.2.2,dif_neg h]
  exact hc.prodMk_nhds (hy.prodMk_nhds ((hw.mass false).prodMk_nhds (hw.mass true)))

assert_kernel_only ranked
assert_kernel_only packet_limit
end TetraStereo.Engine.RingSaddle.Profile.Block
