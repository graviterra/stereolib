import TetraStereo.Combinatorics.UniversalPlaneHub

/-!
# Exact radius and tolerance thresholds for a three-site clause

All admissible squared radii are obtained by moving orthogonally to
the plane of the three tips from their circumcenter. For a common
band containing 41/16 the only possible new assignments have three
equal signs. They appear exactly at band width one.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Hub
open HexagonStrip

def AtSq (t d : ℝ) (a b c : Bool) (q : V) :=
  ‖q - tip (t-1) a‖^2 = d ∧ ‖q - tip t b‖^2 = d ∧ ‖q - tip (t+1) c‖^2 = d

noncomputable def threshold (a c : Bool) : ℝ := if a = c then 25/16 else 5/2

variable {t d : ℝ} {a b c : Bool} {q : V}

private theorem projected (h : AtSq t d a b c q) :
    q 0 = point t a b c 0 ∧ q 2 = point t a b c 2 := by
  have nae := forces_any h.1 h.2.1 h.2.2
  obtain ⟨ha, hb, hc⟩ := h
  rw [(point_coords t a b c).1, (point_coords t a b c).2.2]
  cases a <;> cases b <;> cases c <;> simp at nae <;>
    norm_num [tip_dist, offset] at ha hb hc ⊢ <;> constructor <;> linarith only [ha, hb, hc]

private theorem radius (ok : ¬ (a = b ∧ b = c))
    (x : q 0 = point t a b c 0) (z : q 2 = point t a b c 2) :
    AtSq t (threshold a c + (q 1)^2) a b c q := by
  have y : (point t a b c 1)^2 + threshold a c = 41/16 := by
    rw [(point_coords t a b c).2.1]
    cases a <;> cases c <;> norm_num [offset, threshold]
  obtain ⟨ha, hb, hc⟩ := fits t a b c ok
  simp only [AtSq, tip_dist, x, z] at ha hb hc ⊢
  exact ⟨by linarith only [ha, y], by linarith only [hb, y], by linarith only [hc, y]⟩

theorem atSq_iff : AtSq t d a b c q ↔ ¬ (a = b ∧ b = c) ∧
    q 0 = point t a b c 0 ∧ q 2 = point t a b c 2 ∧ d = threshold a c + (q 1)^2 := by
  constructor
  · intro h
    have ok := forces_any h.1 h.2.1 h.2.2
    obtain ⟨x, z⟩ := projected h
    exact ⟨ok, x, z, h.1.symm.trans (radius ok x z).1⟩
  rintro ⟨ok, x, z, rfl⟩
  exact radius ok x z

theorem exists_atSq (t d : ℝ) (a b c : Bool) :
    (∃ q, AtSq t d a b c q) ↔ ¬ (a = b ∧ b = c) ∧ threshold a c ≤ d := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨ok, _, _, rfl⟩ := atSq_iff.mp h
    exact ⟨ok, le_add_of_nonneg_right (sq_nonneg _)⟩
  rintro ⟨ok, hd⟩
  refine ⟨!₂[point t a b c 0, Real.sqrt (d - threshold a c), point t a b c 2],
    atSq_iff.mpr ⟨ok, rfl, rfl, ?_⟩⟩
  change d = threshold a c + Real.sqrt (d - threshold a c)^2
  rw [Real.sq_sqrt (sub_nonneg.mpr hd)]
  ring

theorem all_nae_iff (t d : ℝ) :
    (∀ a b c, (∃ q, AtSq t d a b c q) ↔ ¬ (a = b ∧ b = c)) ↔ 5/2 ≤ d := by
  constructor
  · intro h
    exact ((exists_atSq t d true true false).mp ((h true true false).mpr (by decide))).2
  intro hd a b c
  rw [exists_atSq, and_iff_left]
  unfold threshold
  split <;> linarith

def Band (t l h : ℝ) (a b c : Bool) (q : V) :=
  ‖q - tip (t-1) a‖^2 ∈ Set.Icc l h ∧ ‖q - tip t b‖^2 ∈ Set.Icc l h ∧
    ‖q - tip (t+1) c‖^2 ∈ Set.Icc l h

theorem equal_band_iff (t l h : ℝ) (s : Bool) (hl : 0 ≤ l) :
    (∃ q, Band t l h s s s q) ↔ 1 ≤ h-l := by
  constructor
  · rintro ⟨q, ha, hb, hc⟩
    have id : ‖q - tip (t-1) s‖^2 + ‖q - tip (t+1) s‖^2 -
        2 * ‖q - tip t s‖^2 = 2 := by
      simp only [tip_dist]
      ring
    linarith only [id, ha.2, hb.1, hc.2]
  intro width
  let q : V := !₂[t, Real.sqrt l, if s then 1 else -1]
  have x : q 0 = t := rfl
  have y : (q 1)^2 = l := Real.sq_sqrt hl
  have z : q 2 = if s then 1 else -1 := rfl
  refine ⟨q, ?_⟩
  simp only [Band, Set.mem_Icc, tip_dist, x, y, z]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem band_iff (t l h : ℝ) (a b c : Bool) (hl : 0 ≤ l) (mem : 41/16 ∈ Set.Icc l h) :
    (∃ q, Band t l h a b c q) ↔ ¬ (a = b ∧ b = c) ∨ 1 ≤ h-l := by
  by_cases eq : a = b ∧ b = c
  · rcases eq with ⟨rfl, rfl⟩
    simp only [equal_band_iff _ _ _ _ hl, and_self, not_true_eq_false, false_or]
  obtain ⟨ha, hb, hc⟩ := fits t a b c eq
  exact iff_of_true ⟨point t a b c, by simpa only [Band, ha, hb, hc] using
    (show _ ∧ _ ∧ _ from ⟨mem, mem, mem⟩)⟩ (.inl eq)

assert_kernel_only atSq_iff
assert_kernel_only exists_atSq
assert_kernel_only all_nae_iff
assert_kernel_only equal_band_iff
assert_kernel_only band_iff

end TetraStereo.Combinatorics.UniversalStereo.Plane.Hub
