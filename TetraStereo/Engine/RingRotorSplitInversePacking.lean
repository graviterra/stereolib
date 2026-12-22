import Mathlib.Data.Fintype.BigOperators
import TetraStereo.Engine.RingRotorSplitInverseDepth

/-! # Sharp packing obstruction for worst-case finite precision -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Finset Bridge

/-- Greedily remove a largest point. Closed error balls require strict gaps. -/
theorem packing {ι : Type*} (f : ι → ℝ) {r : ℝ}
    (lo : ∀ i, 0 ≤ f i) (gap : ∀ i j, i ≠ j → 2*r < |f i - f j|)
    (s : Finset ι) (hs : 1 < s.card) :
    ∃ i ∈ s, ((s.card:ℝ)-1)*(2*r) < f i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨i,hi,hm⟩ := s.exists_max_image f (card_pos.mp (by omega))
    refine ⟨i,hi,?_⟩
    have hc := card_erase_of_mem hi
    have step (j) (hj : j ∈ s.erase i) : 2*r < f i - f j := by
      have hh := gap i j (mem_erase.mp hj).1.symm
      rwa [abs_of_nonneg (sub_nonneg.mpr (hm j (mem_erase.mp hj).2))] at hh
    by_cases he : 1 < (s.erase i).card
    · obtain ⟨j,hj,hb⟩ := ih _ (erase_ssubset hi) he
      have ha : (s.card:ℝ) = ((s.erase i).card:ℝ) + 1 := by
        exact_mod_cast (show s.card = (s.erase i).card + 1 by omega)
      rw [ha]
      linarith [step j hj]
    · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by omega)
      have ha : (s.card:ℝ) = 2 := by exact_mod_cast (show s.card = 2 by omega)
      rw [ha]
      linarith [step j hj,lo j]

/-- One extension for each word is enough to defeat any deterministic decoder.
This includes equality at the proposed error radius. -/
theorem blocked {m : ℕ} (hm : 0 < m) (f : (Fin m → Bool) → ℝ)
    {U r : ℝ} (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ U)
    (hr : U / (2*(2^m-1)) ≤ r) (read : ℝ → Fin m → Bool) :
    ∃ i y, |y-f i| ≤ r ∧ read y ≠ i := by
  classical
  by_contra! h
  have gap (i j) (hd : i ≠ j) : 2*r < |f i - f j| := by
    by_contra! he
    obtain ⟨ha,hb⟩ := abs_le.mp he
    have a := h i ((f i + f j)/2) (abs_le.mpr (by constructor <;> linarith))
    have b := h j ((f i + f j)/2) (abs_le.mpr (by constructor <;> linarith))
    exact hd (a.symm.trans b)
  have hc : (univ : Finset (Fin m → Bool)).card = 2^m := by
    simp
  have hp : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) hm.ne'
  obtain ⟨i,_,hg⟩ := packing f lo gap univ (hc.symm ▸ hp)
  rw [hc] at hg
  push_cast at hg
  have hh : (1:ℝ) < 2^m := by exact_mod_cast hp
  linarith [hi i,(div_le_iff₀ (by linarith : (0:ℝ) < 2*(2^m-1))).mp hr]

theorem Channel.packing_obstruction {p q : Pair} {x r : ℝ} (I : Channel p q x)
    {m : ℕ} (hm : 0 < m) (S : (Fin m → Bool) → ℕ → Pair)
    (hs : ∀ w j, symbol p q (S w j)) (hr : ceiling q x / (2*(2^m-1)) ≤ r)
    (read : ℝ → Fin m → Bool) :
    ∃ w y, |y-infoAt (S w) 0 x| ≤ r ∧ read y ≠ w :=
  blocked hm (fun w => infoAt (S w) 0 x)
    (fun w => (info_pos (S w) 0 x I.pos).le) (fun w => I.ceiling_bound (hs w 0)) hr read

assert_kernel_only packing
assert_kernel_only blocked
assert_kernel_only Channel.packing_obstruction
end TetraStereo.Engine.RingSaddle.Inverse
