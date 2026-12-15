import TetraStereo.Combinatorics.UniversalPlaneBandDecision

/-!
# The exact least common error has three possible values

Keep all frame and copy readings exact. Around the fixed squared leg
target 15/8, a quarter of error admits adjacent equal signs, and a half
admits uniform signs. These two changes exhaust the transitions even
for a system of arbitrarily many overlapping clauses.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE

theorem window_cut {e : ℝ} (thin : e < 1/2) :
    Hub.adjacentCut (15/8-e) (15/8+e) ≤ 15/8+e ↔ 1/4 ≤ e := by
  rw [Hub.adjacentCut,max_eq_left (by linarith)]
  have pos : 0 < 5/4-e := by linarith
  constructor
  · intro high
    by_contra! small
    nlinarith only [high,mul_pos (sub_pos.mpr small) pos]
  intro big
  nlinarith only [mul_nonneg (sub_nonneg.mpr big) pos.le]

theorem window_hard (e : ℝ) :
    Hard (15/8-e) (15/8+e) ↔ 1/4 ≤ e ∧ e < 1/2 := by
  constructor
  · rintro ⟨width,cut⟩
    have thin : e < 1/2 := by linarith
    exact ⟨(window_cut thin).mp cut,thin⟩
  rintro ⟨big,thin⟩
  exact ⟨by linarith,(window_cut thin).mpr big⟩

theorem window_permits {e : ℝ} (he : 0 ≤ e) (a b c : Bool) :
    Hub.Permits (15/8-e) (15/8+e) a b c ↔
    (a = c ∧ a ≠ b) ∨ (1/4 ≤ e ∧ ¬ (a = b ∧ b = c)) ∨ 1/2 ≤ e := by
  have alt : (25:ℝ)/16 ≤ 15/8+e := by linarith
  have high : (1:ℝ) < 15/8+e := by linarith
  have width : (1:ℝ) ≤ 15/8+e-(15/8-e) ↔ 1/2 ≤ e := by constructor <;> intro <;> linarith
  by_cases ac : a = c
  · subst c
    by_cases ab : a = b
    · subst b
      simp only [Hub.Permits,if_true,high,width]
      simp
    simp [Hub.Permits,ab,alt]
  have diff : ¬ (a = b ∧ b = c) := fun hh => ac (hh.1.trans hh.2)
  simp only [Hub.Permits,ac,if_false,false_and,false_or,diff,not_false_eq_true,and_true]
  rcases lt_or_ge e (1/2) with thin | wide
  · rw [window_cut thin,or_iff_left (not_le.mpr thin)]
  rw [Hub.adjacentCut,max_eq_right (by linarith)]
  exact iff_of_true (by norm_num; linarith) (.inr wide)

variable {n m : ℕ} (C : Fin m → Clause n)

def Alternates := ∃ s : Fin n → Bool, ∀ j, eval s (C j).1 = eval s (C j).2.2 ∧
    eval s (C j).1 ≠ eval s (C j).2.1

def Mixed := ∃ s : Fin n → Bool, ∀ j, Accepts s (C j)

theorem system_window (e : ℝ) (he : 0 ≤ e) :
    System C (15/8-e) (15/8+e) ↔
      Alternates C ∨ (1/4 ≤ e ∧ Mixed C) ∨ 1/2 ≤ e := by
  rw [system_allowed _ _ _ (by linarith)]
  simp only [Allowed,window_permits he]
  constructor
  · rintro ⟨s,hs⟩
    rcases lt_or_ge e (1/2) with thin | wide
    · rcases lt_or_ge e (1/4) with small | large
      · left
        exact ⟨s,fun j => (hs j).resolve_right fun h => h.elim
          (fun hi => (not_le.mpr small) hi.1) (not_le.mpr thin)⟩
      right
      left
      refine ⟨large,s,fun j => ?_⟩
      rcases hs j with ha | hb | hc
      · exact fun bad => ha.2 bad.1
      · exact hb.2
      exact ((not_le.mpr thin) hc).elim
    exact .inr (.inr wide)
  rintro (⟨s,hs⟩ | ⟨big,s,hs⟩ | wide)
  · exact ⟨s,fun j => .inl (hs j)⟩
  · exact ⟨s,fun j => .inr (.inl ⟨big,hs j⟩)⟩
  exact ⟨fun _ => false,fun _ => .inr (.inr wide)⟩

def Errors := {e : ℝ | 0 ≤ e ∧ System C (15/8-e) (15/8+e)}

theorem error_trichotomy :
    (Alternates C ∧ IsLeast (Errors C) 0) ∨
    (¬ Alternates C ∧ Mixed C ∧ IsLeast (Errors C) (1/4)) ∨
    (¬ Mixed C ∧ IsLeast (Errors C) (1/2)) := by
  by_cases a : Alternates C
  · exact .inl ⟨a,⟨le_rfl,(system_window C _ le_rfl).mpr (.inl a)⟩,fun _ h => h.1⟩
  right
  by_cases b : Mixed C
  · left
    refine ⟨a,b,⟨by norm_num,(system_window C _ (by norm_num)).mpr
      (.inr (.inl ⟨le_rfl,b⟩))⟩,?_⟩
    intro e h
    rcases (system_window C e h.1).mp h.2 with x | x | x
    · exact (a x).elim
    · exact x.1
    linarith
  right
  refine ⟨b,⟨by norm_num,(system_window C _ (by norm_num)).mpr (.inr (.inr le_rfl))⟩,?_⟩
  intro e h
  rcases (system_window C e h.1).mp h.2 with x | x | x
  · exact (a x).elim
  · exact (b x.2).elim
  exact x

assert_kernel_only window_cut
assert_kernel_only window_hard
assert_kernel_only window_permits
assert_kernel_only system_window
assert_kernel_only error_trichotomy
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
