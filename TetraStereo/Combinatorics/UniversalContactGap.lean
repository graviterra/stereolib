import TetraStereo.Combinatorics.UniversalContactNestedRoots
import TetraStereo.Combinatorics.UniversalContactSimplePose

/-!
# A disconnected contact defeats common-parameter sampling

The first two tip parameters are 1 and 2. Restrict their squared
separation to the union of two singleton bands, 1/3 and 2. There is
a feasible point of each parity but no common point. A third tip at
parameter 3/2, with two ordinary bands, forces equal signs. Every
contact separately admits the right endpoint, yet all three together
are feasible only at the left endpoint.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Gap

open Set HexagonStrip

def permits (P : Bool) (s : ℝ) :=
  branch 2 1 2 P s = 1/3 ∨ branch 2 1 2 P s = 2

theorem permits_iff (P : Bool) {s : ℝ} (hs : s ∈ Icc (1:ℝ) (12/7)) :
    permits P s ↔ s = if P then 1 else 12/7 := by
  have cap : s ≤ 2 := hs.2.trans (by norm_num)
  have bounds := branch_bounds (a := 1) (b := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) cap
  have circ := branch_circle (a := 1) (b := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) cap P
  norm_num at bounds
  constructor
  · rintro (h|h) <;> rw [h] at circ <;> cases P <;> norm_num at * <;> linarith
  intro eq
  subst s
  have r : Real.sqrt 144 = 12 := by
    rw [show (144:ℝ) = (12:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have v : Real.sqrt 49 = 7 := by
    rw [show (49:ℝ) = (7:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have w : Real.sqrt 16 = 4 := by
    rw [show (16:ℝ) = (4:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  cases P
  · right
    norm_num [branch,min_def,r,v]
  left
  norm_num [branch,min_def,w]

theorem no_common :
    (∀ P, ∃ s ∈ Icc (1:ℝ) (12/7), permits P s) ∧
      ¬ ∃ s ∈ Icc (1:ℝ) (12/7), ∀ P, permits P s := by
  constructor
  · intro P
    have mem : (if P then 1 else 12/7 : ℝ) ∈ Icc (1:ℝ) (12/7) := by
      split <;> norm_num
    exact ⟨_,mem,(permits_iff P mem).mpr rfl⟩
  rintro ⟨s,h,both⟩
  have a := (permits_iff true h).mp (both true)
  have b := (permits_iff false h).mp (both false)
  norm_num at a b
  linarith

def close (a : ℝ) (P : Bool) (s : ℝ) :=
  branch 2 a (3/2) P s ∈ Icc (0:ℝ) (1/2)

theorem close_iff {a : ℝ} (ha : a = 1 ∨ a = 2) (P : Bool)
    {s : ℝ} (hs : s ∈ Icc (1:ℝ) (12/7)) :
    close a P s ↔ P = true := by
  have cap : s ≤ 2 := hs.2.trans (by norm_num)
  have pos : 0 < a := by rcases ha with rfl|rfl <;> norm_num
  have up : (2:ℝ) ≤ 4-a := by rcases ha with rfl|rfl <;> norm_num
  have bounds := branch_bounds (b := 3/2) pos (by norm_num) (by norm_num) up (by norm_num) cap
  have mid : |a-3/2| = 1/2 := by rcases ha with rfl|rfl <;> norm_num
  rw [mid] at bounds
  cases P
  · have circ := branch_circle (b := 3/2) pos (by norm_num) (by norm_num) up (by norm_num) cap false
    refine ⟨fun h => ?_, by simp⟩
    rw [le_antisymm h.2 bounds.2] at circ
    rcases ha with rfl|rfl <;> linarith only [hs.2,circ]
  exact iff_of_true ⟨branch_nonneg pos (by norm_num) (by norm_num) up (by norm_num) cap true,
      bounds.1⟩ rfl

def joint (s : ℝ) (b : Fin 3 → Bool) :=
  permits (b 0 == b 1) s ∧ close 1 (b 0 == b 2) s ∧ close 2 (b 1 == b 2) s

theorem joint_iff {s : ℝ} (hs : s ∈ Icc (1:ℝ) (12/7)) :
    (∃ b, joint s b) ↔ s = 1 := by
  simp only [joint,close_iff (Or.inl rfl) _ hs,close_iff (Or.inr rfl) _ hs,
    permits_iff _ hs,beq_iff_eq]
  constructor
  · rintro ⟨b,e,a,c⟩
    simpa [a,c] using e
  exact fun e => ⟨fun _ => true,by simpa using e,rfl,rfl⟩

theorem rejects_feasible :
    (∃ P, permits P (12/7)) ∧ (∃ P, close 1 P (12/7)) ∧ (∃ P, close 2 P (12/7)) ∧
      (∃ b, joint 1 b) ∧ ¬ ∃ b, joint (12/7) b := by
  have m : (12/7:ℝ) ∈ Icc (1:ℝ) (12/7) := by norm_num
  exact ⟨⟨false,(permits_iff false m).mpr rfl⟩,⟨true,(close_iff (Or.inl rfl) true m).mpr rfl⟩,
    ⟨true,(close_iff (Or.inr rfl) true m).mpr rfl⟩,
    (joint_iff (by norm_num : (1:ℝ) ∈ Icc (1:ℝ) (12/7))).mpr rfl,
    mt (joint_iff m).mp (by norm_num)⟩

noncomputable def k : Fin 3 → ℝ := ![1,2,3/2]

def screen (p : Fin 3 ⊕ Fin 3 → V) :=
  (sepSq p 0 1 = 1/3 ∨ sepSq p 0 1 = 2) ∧
    sepSq p 0 2 ∈ Icc (0:ℝ) (1/2) ∧ sepSq p 1 2 ∈ Icc (0:ℝ) (1/2)

theorem pose_iff {s : ℝ} (hs : s ∈ Icc (1:ℝ) (12/7)) :
    (∃ p, AtBase k s p ∧ Function.Injective p ∧ screen p) ↔ s = 1 := by
  have pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
  have cap : s ≤ 2 := hs.2.trans (by norm_num)
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have peak : Peak k 2 := by
    refine ⟨?_,1,rfl⟩
    intro i
    fin_cases i <;> norm_num [k]
  have agree {p : Fin 3 ⊕ Fin 3 → V} {b : Fin 3 → Bool} (hp : AtBase k s p)
      (m : Marks b p) : screen p ↔ joint s b := by
    unfold screen
    have e := m.dist hp pos cap (by norm_num)
    rw [← e 0 1,← e 0 2,← e 1 2]
    rfl
  rw [← joint_iff hs]
  constructor
  · rintro ⟨p,hp,_,ok⟩
    obtain ⟨b,m⟩ := marks_exist p
    exact ⟨b,(agree hp m).mp ok⟩
  rintro ⟨b,ok⟩
  obtain ⟨p,hp,m⟩ := peak.marked hk pos (by linarith only [cap]) b
  refine ⟨p,hp,(m.injective_iff hp pos hk).mpr ?_,(agree hp m).mpr ok⟩
  intro i j ne eq
  exfalso
  apply ne
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [k] at eq

assert_kernel_only pose_iff
assert_kernel_only no_common
assert_kernel_only joint_iff
assert_kernel_only rejects_feasible

end TetraStereo.Combinatorics.Universal.Flip.Fan.Gap
