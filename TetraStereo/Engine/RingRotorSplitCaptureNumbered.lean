import TetraStereo.Engine.RingRotorSplitCaptureExact

/-! # Canonical separating panels for any finite ordered switch set, including the empty set -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}


def probes (b d : ℝ) (z : Fin k → ℝ) (i : Fin (k+1)) :=
  if h : i.val = 0 then b else if h' : i.val < k then
    (z ⟨i.val-1,by omega⟩ + z ⟨i.val,h'⟩) / 2 else d

theorem dividers {z : Fin k → ℝ} (hz : StrictMono z) (hp : ∀ i, z i ∈ Ioo b d)
    (i : Fin k) :
    z i ∈ Ioo (probes b d z i.castSucc) (probes b d z i.succ) := by
  constructor
  · simp only [probes, Fin.val_castSucc]
    split
    · exact (hp i).1
    · rw [dif_pos i.isLt]
      have ht : z ⟨i.val-1,by omega⟩ < z i := hz (by change i.val-1 < i.val; omega)
      linarith
  · simp only [probes,Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    split
    · next h =>
        have ht : z i < z ⟨i.val+1,h⟩ := hz (by change i.val < i.val+1; omega)
        simp only [Nat.add_sub_cancel]
        linarith
    · exact (hp i).2

theorem make_partition (hd : b < d) {z : Fin k → ℝ} (hz : StrictMono z)
    (hp : ∀ i, z i ∈ Ioo b d) (hs : ∀ i, ∃ up, SignedTurn f (z i) up)
    (hk : (marks f b d).1 = k) : Partition f b d (probes b d z) := by
  have h0 := dividers hz hp
  have hm : StrictMono (probes b d z) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => (h0 i).1.trans (h0 i).2
  refine ⟨hm,?_,fun i => ⟨z i,h0 i,hs i⟩,hk⟩
  intro i
  unfold probes
  split
  · exact ⟨le_rfl,hd.le⟩
  · split
    · next h j =>
        obtain ⟨h₁,h₂⟩ := hp ⟨i.val-1,by omega⟩
        obtain ⟨h₃,h₄⟩ := hp ⟨i.val,j⟩
        constructor <;> linarith
    · exact ⟨hd.le,le_rfl⟩

def numbered (f : ℝ → ℝ) (b d : ℝ) (i : Fin (marks f b d).1) : ℝ :=
  (turnSetList f b d).orderIsoOfFin (show (turnSetList f b d).card = (marks f b d).1 by rfl) i

theorem numbered_partition (hd : b < d) (hs : strictOn f b d) :
    Partition f b d (probes b d (numbered f b d)) := by
  have hu (i : Fin (marks f b d).1) :
      numbered f b d i ∈ Ioo b d ∧ SignedTurn f (numbered f b d i) (rising f (numbered f b d i)) := by
    obtain ⟨A,he,hA,_⟩ := hs
    apply hA
    have hset : turnSetList f b d = A := by simp [turnSetList,← he]
    rw [← hset]
    exact ((turnSetList f b d).orderIsoOfFin
      (show (turnSetList f b d).card = (marks f b d).1 by rfl) i).property
  refine make_partition hd ?_ (fun i => (hu i).1)
    (fun i => ⟨_,(hu i).2⟩) rfl
  intro i j hij
  exact ((turnSetList f b d).orderIsoOfFin
    (show (turnSetList f b d).card = (marks f b d).1 by rfl)).strictMono hij

assert_kernel_only numbered_partition
end TetraStereo.Engine.RingSaddle.Vary.Anchor
