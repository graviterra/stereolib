import TetraStereo.Combinatorics.UniversalDesignIrrational

/-!
# Sharp probe counts for the six-site hand table

Three entries are necessary and sufficient to identify the target
among all positive lengths. If we know some word is accepted, two
entries suffice and one never does. A probe asks about one whole word.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Design

def Agrees (r : ℝ) (b : Word) : Prop := Admits (r^2) b ↔ Uniform b

def Possible (s : ℝ) : Prop := ∃ b, Admits s b

theorem left_table (b : Word) : Admits ((1/2)^2) b ↔ b 1 = b 2 := by
  rw [table]
  norm_num

theorem right_table (b : Word) : Admits ((2/3)^2) b ↔ b 0 = b 2 := by
  rw [table]
  norm_num

theorem empty_table (b : Word) : ¬ Admits 1 b := by
  rw [table]
  norm_num

theorem possible_sides : Possible ((1/2)^2) ∧ Possible ((2/3)^2) :=
  ⟨⟨reference,(left_table _).mpr rfl⟩,⟨reference,(right_table _).mpr rfl⟩⟩

/-- The alternatives differ from the target on three disjoint sets of words. -/
theorem two_probes (a b : Word) :
    (Agrees (1/2) a ∧ Agrees (1/2) b) ∨
    (Agrees (2/3) a ∧ Agrees (2/3) b) ∨
    (Agrees 1 a ∧ Agrees 1 b) := by
  simp only [Agrees,left_table,right_table,one_pow,empty_table,Uniform]
  tauto

/-- When a nonempty table is promised, the two negative answers suffice. -/
theorem nonempty_iff (s : ℝ) :
    Possible s ∧ ¬ Admits s flipX ∧ ¬ Admits s flipQ ↔ s = 1/3 := by
  constructor
  · rintro ⟨⟨w,hw⟩,a,c⟩
    have ne : s ≠ 1 := fun e => empty_table w (e ▸ hw)
    obtain ⟨hs,ht,_⟩ := (table s w).mp hw
    rcases lt_trichotomy s (1/3) with h|h|h
    · have nq : s ≠ 25/9 := by linarith only [h]
      exact (a ((table s flipX).mpr ⟨hs,ht,⟨fun e => (ne e).elim,
        fun e => (nq e).elim⟩,Or.inr h,Or.inl rfl⟩)).elim
    · exact h
    exact (c ((table s flipQ).mpr ⟨hs,ht,⟨fun e => (ne e).elim,
      fun _ => by decide⟩,Or.inl rfl,Or.inr (Or.inr h)⟩)).elim
  intro eq
  obtain ⟨h,a,c⟩ := (three_rows s).mpr eq
  exact ⟨⟨reference,h⟩,a,c⟩

theorem one_probe (b : Word) : Agrees (1/2) b ∨ Agrees (2/3) b := by
  simp only [Agrees,left_table,right_table,Uniform]
  tauto

assert_kernel_only left_table
assert_kernel_only right_table
assert_kernel_only empty_table
assert_kernel_only possible_sides
assert_kernel_only two_probes
assert_kernel_only nonempty_iff
assert_kernel_only one_probe

end TetraStereo.Combinatorics.Universal.Flip.Fan.Design
