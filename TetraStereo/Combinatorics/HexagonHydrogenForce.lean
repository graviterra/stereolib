import TetraStereo.Combinatorics.HexagonHydrogenChart
import TetraStereo.Combinatorics.HexagonFrameBasis

/-!
# Occupancy and contact certificates

Derive the two-ray occupation rule from a four-site tetrahedral shell,
then check forced carbon sites by exact arithmetic in the frame chart.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {C : V → Prop} {H : V → V → Prop} {cc ch hh : ℝ}

/-- Each carbon has four occupied tetrahedral directions, including
every direction to another carbon at unit distance. -/
def Shells (C : V → Prop) (H : V → V → Prop) : Prop :=
  ∀ p, C p → ∃ u : Fin 4 → V,
    (∀ i, ‖u i‖^2 = 1) ∧
    (∀ i j, i ≠ j → ⟪u i,u j⟫_ℝ = -1/3) ∧
    (∀ i, Filled C H p (u i)) ∧
    ∀ q, C q → ‖q-p‖^2 = 1 → ∃ i, q-p = u i

theorem Shells.saturated (h : Shells C H) : Saturated C H := by
  intro p x y r hp hx hy hr
  obtain ⟨u,hunit,hdot,hfill,hall⟩ := h p hp
  obtain ⟨i,hi⟩ := hall x hx hr.aa
  obtain ⟨j,hj⟩ := hall y hy hr.bb
  rw [hi,hj] at hr
  have hij : i ≠ j := by
    intro he
    have hc := hr.ab
    rw [he, real_inner_self_eq_norm_sq, hunit] at hc
    norm_num at hc
  have rest : ∀ s t : Fin 4, s ≠ t → ∃ k l : Fin 4,
      s ≠ k ∧ t ≠ k ∧ s ≠ l ∧ t ≠ l ∧ k ≠ l := by decide +kernel
  obtain ⟨k,l,hik,hjk,hil,hjl,hkl⟩ := rest i j hij
  have hk : Tetra (u i) (u j) (u k) :=
    ⟨hunit i,hunit j,hunit k,hr.ab,hdot i k hik,hdot j k hjk⟩
  have hl : Tetra (u i) (u j) (u l) :=
    ⟨hunit i,hunit j,hunit l,hr.ab,hdot i l hil,hdot j l hjl⟩
  rcases hk.complete hr with h₁|h₁
  · rw [h₁]; exact hfill k
  rcases hk.complete hl with h₂|h₂
  · have hf := hdot k l hkl
    rw [h₂,real_inner_self_eq_norm_sq,hunit] at hf
    norm_num at hf
  rw [h₁,← h₂]
  exact hfill l

/-- h and m store 27 times the HH and mixed squared separations in pm². -/
abbrev Contact (p q r s : Code) (h m : ℤ) : Prop :=
  sq (p-q) ≠ 0 ∧ closeSq p q r s 109 109 = h ∧
  closeSq p q r s 109 154 = m ∧ closeSq q p s r 109 154 = m ∧ m ≠ 320787

variable {O a b c : V} {p q r s x y z w : Code}

theorem occupy (T : Tetra a b c) (G : Saturated C H)
    (hp : C (point O a b c p)) (hx : C (point O a b c x)) (hy : C (point O a b c y))
    (hs : Slot p x y r) :
    Filled C H (point O a b c p) (point O a b c r - point O a b c p) :=
  G hp hx hy (slot_frame T O hs)

theorem contact_force (T : Tetra a b c) (G : Screen C H cc ch hh)
    (hp : C (point O a b c p)) (hx : C (point O a b c x)) (hy : C (point O a b c y))
    (hq : C (point O a b c q)) (hz : C (point O a b c z)) (hw : C (point O a b c w))
    {h m : ℤ} (hs : Slot p x y r) (hs' : Slot q z w s) (hc : Contact p q r s h m)
    (hh' : (h:ℝ) / 27 ≤ hh) (hm : (m:ℝ) / 27 ≤ ch) :
    C (point O a b c r) ∧ C (point O a b c s) := by
  obtain ⟨hneq,h₁,h₂,h₃,h₄⟩ := hc
  have h₁' := gap_pm T O (mix p r 109) (mix q s 109)
  have h₂' := gap_pm T O (mix p r 109) (mix q s 154)
  have h₃' := gap_pm T O (mix q s 109) (mix p r 154)
  unfold closeSq at h₁ h₂ h₃
  rw [hydrogen_pm, hydrogen_pm, h₁] at h₁'
  rw [hydrogen_pm, carbon_pm, h₂] at h₂'
  rw [hydrogen_pm, carbon_pm, h₃] at h₃'
  have hm' : (m:ℝ)/27 ≠ 11881 := by
    intro hbad
    exact h₄ (by exact_mod_cast (show (m:ℝ) = 320787 by linarith only [hbad]))
  have hxy := occupy T G.filled hp hx hy hs
  have hzw := occupy T G.filled hq hz hw hs'
  have rx := force_pair G hxy hzw (distinct_points T O hneq)
    (h₁'.trans_le hh') (by rw [add_sub_cancel, h₂']; exact hm)
    (by rw [add_sub_cancel, h₂']; exact hm') (by rw [add_sub_cancel, h₃']; exact hm)
    (by rw [add_sub_cancel, h₃']; exact hm')
  simpa only [add_sub_cancel] using rx

theorem close_carbon (T : Tetra a b c) (O : V) (r s : Code) :
    gap (point O a b c r) (point O a b c s) =
      23716 * (sq (r-s) : ℝ) / 27 := by
  rw [gap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_point T]
  ring

assert_kernel_only Shells.saturated
assert_kernel_only contact_force
assert_kernel_only close_carbon

end
end TetraStereo.Combinatorics.HexagonHydrogen
