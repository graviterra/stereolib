import TetraStereo.Engine.RingRotorSplitGapsWindow
import Mathlib.Topology.UnitInterval

/-! # From one quiet neighborhood at each point to counts on the compact remainder -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Inverse
open Response.Clock
variable {K : ℕ → Curve} {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v : ℝ} {j k : ℕ} {f : ℝ → ℝ}

def QuietNear (K : ℕ → Curve) (L : ℕ → ℝ) (z : ℝ) :=
  ∃ a b : ℝ, z ∈ Ioo a b ∧ ∀ x y : ℝ, x ∈ Ioo a b → y ∈ Ioo a b → x ≤ y → Window K L x y 0

theorem quiet_compact (hp : ∀ n, 0 < L n) (hs : ∀ᶠ n in atTop, Admissible (K n))
    (hl : l ≤ h) (hq : ∀ z ∈ Icc l h, QuietNear K L z) : Window K L l h 0 := by
  choose a b hab hh using (fun z : Icc l h => hq z z.2)
  let C := fun z : Icc l h => (Subtype.val : Icc l h → ℝ) ⁻¹' Ioo (a z) (b z)
  have ho : ∀ z, IsOpen (C z) := fun _ => isOpen_Ioo.preimage continuous_subtype_val
  have hc : univ ⊆ ⋃ z, C z := fun z _ => mem_iUnion.mpr ⟨z,hab z⟩
  obtain ⟨t,h₀,hm,⟨m,hf⟩,hg⟩ := exists_monotone_Icc_subset_open_cover_Icc hl ho hc
  have segment (i : ℕ) : Window K L (t i) (t (i+1)) 0 := by
    obtain ⟨z,hz⟩ := hg i
    have hi := hm (Nat.le_succ i)
    exact hh z _ _ (hz (left_mem_Icc.mpr hi)) (hz (right_mem_Icc.mpr hi)) hi
  have full (i : ℕ) : Window K L (t 0) (t (i+1)) 0 := by
    induction i with
    | zero => exact segment 0
    | succ i ih => exact ih.join (segment (i+1)) hp hs
  simpa only [h₀,hf (m+1) (Nat.le_succ m)] using full m

theorem quiet_mono {i j : ℕ} {A : ℕ → ℝ} (ha : 0 < α) (hi : 0 < i) (hj : i < j)
    (high : Bool) {a b : ℝ} (hl : l ≤ a) (hh : b ≤ h) :
    quiet high α A i j a b ≤ quiet high α A i j l h := by
  have hd := direct_pos ha.le A hi
  have hd' := direct_pos ha.le A hj
  have hr := resistance_pos A hi
  have hr' := resistance_pos A hj
  cases high <;> simp only [quiet,steadyError,Bool.false_eq_true,↓reduceIte] <;> gcongr

theorem quiet_near (ha : 0 < α) (ht : Tracks f S L v) (hN : Long N L v) (hl : l < z) (hh : z < h)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, Cell α (S n) (N n) (l*L n) (h*L n) 0 δ) :
    QuietNear (response ha S N) L z := by
  refine ⟨l,h,⟨hl,hh⟩,fun x y hx hy hxy => window_of_cells ha ht hN hxy ?_⟩
  intro δ hδ
  filter_upwards [hc δ hδ] with n hn
  rcases hn with ⟨_,high,i,j,hi,hj,hk,h₁,h₂⟩|⟨hj,_⟩
  · have hu := mul_le_mul_of_nonneg_right hx.1.le (ht.scale n).le
    have hv := mul_le_mul_of_nonneg_right hy.2.le (ht.scale n).le
    exact Or.inl ⟨rfl,high,i,j,hi,hj,hk,
      (quiet_mono ha hi hj high hu (add_le_add hv le_rfl)).trans_lt h₁,
      (mul_le_mul_of_nonneg_left (quiet_mono ha hi hj high hu hv) (by norm_num)).trans h₂⟩
  · contradiction

assert_kernel_only quiet_compact
assert_kernel_only quiet_near

end TetraStereo.Engine.RingSaddle.Profile.Block
