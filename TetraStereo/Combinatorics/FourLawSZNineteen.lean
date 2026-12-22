import TetraStereo.Combinatorics.FourLawSZAnchors

/-! The two 19-site examples. Every finite computation uses kernel reduction. -/
namespace TetraStereo.Four.Completion.At19
open Law Law.Spectral Law.Spectral.Select Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
abbrev Word := ZMod 19 → Bool
def A : Word := fun i => [0,3,5,6,7,10,12,15,18].contains i.val
def B : Word := fun i => [1,3,4,7,8,10,11,15,17].contains i.val

abbrev Active (s : ℕ) := s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 5 ∨ s = 7 ∨ s = 8
abbrev Key (i : ℕ) := i = 1 ∨ i = 3 ∨ i = 6
abbrev Edge (i j : ℕ) := Active ((26-(i+j))%9)

theorem coverage : ∀ j : Fin 10, Edge 1 j.val ∨ Edge 3 j.val ∨ Edge 6 j.val := by
  decide +kernel

structure Witness (x : Word) : Prop where
  mass_ne : (ones x).card = 9
  active : ∀ s : Fin 9, Active s.val → U (ones x) s.val 0 ≠ 0
  anchor : ∀ i : Fin 7, Key i.val → U (ones x) i.val 0 = 0 ∧ U (ones x) i.val 1 ≠ 0

theorem checks_A : Witness A := by constructor <;> decide +kernel
theorem checks_B : Witness B := by constructor <;> decide +kernel

variable {x : Word}
theorem visible (h : Witness x) {i j : ℕ} (hi : i ≤ 9) (hj : j ≤ 9) (edge : Edge i j) :
    Visible x 1 i j := by
  refine ⟨(26-(i+j))%9,?_, h.active ⟨_,by omega⟩ edge⟩
  omega

theorem anchor (h : Witness x) (i : ℕ) (key : Key i) (vis : Edge i 0) :
    Anchor x i := by
  have hi : i ≤ 6 := by unfold Key at key; omega
  obtain ⟨z,n⟩ := h.anchor ⟨i,by omega⟩ key
  refine ⟨z,?_,visible h (by omega) (by decide) vis⟩
  change U (ones x) i 0 = 0 at z
  change U (ones x) i 1 ≠ 0 at n
  rw [V,z,zero_mul,sub_zero,mass,zero_M,h.mass_ne]
  exact mul_ne_zero (by decide +kernel) n

theorem spans (h : Witness x) : Spans x 3 := by
  have a := anchor h 1 (by decide) (by decide)
  have b := anchor h 3 (by decide) (by decide)
  have c := anchor h 6 (by decide) (by decide)
  have bb : Visible x 1 3 3 := visible h (by decide) (by decide) (by decide)
  refine ⟨b,bb,fun j hj => ?_⟩
  change j ≤ 9 at hj
  rcases coverage ⟨j,by omega⟩ with v|v|v
  · exact ⟨1,a,visible h (by decide) (by decide) (by decide),visible h (by decide) hj v⟩
  · exact ⟨3,b,bb,visible h (by decide) hj v⟩
  exact ⟨6,c,visible h (by decide) (by decide) (by decide),visible h (by decide) hj v⟩

theorem recover_word (h : Witness x) (y : Word) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  apply spans_six (by decide) (by decide)
    (.inl ⟨3,2,by decide,by decide⟩) _ (spans h)
  rw [zero_M,h.mass_ne]
  decide +kernel

theorem first (y : Word) : parityCounts 6 A = parityCounts 6 y ↔ A ∈ views y :=
  recover_word checks_A y

theorem second (y : Word) : parityCounts 6 B = parityCounts 6 y ↔ B ∈ views y :=
  recover_word checks_B y

theorem same_pairs : Multiplier.hits A = Multiplier.hits B := by
  funext i
  simp only [Multiplier.hits,Multiplier.bits,Multiplier.bundle_at]
  revert i
  decide +kernel

def statistic (x : Word) := entry (ones x) 1 1 2 * U (ones x) 5 0

theorem readings : statistic A = 13 ∧ statistic B = 0 := by
  simp only [statistic,first_entry]
  decide +kernel

theorem separated : parityCounts 6 A ≠ parityCounts 6 B := by
  intro eq
  have w : wt A = wt B := by rw [wt_card,wt_card,checks_A.mass_ne,checks_B.mass_ne]
  have tie : Tie6 A B := ⟨w,no_tie (by decide) _, (one_arity (by decide) (by decide)).mp eq⟩
  have e : statistic A = statistic B :=
    mixed_match (r := 1) (i := 1) (j := 2) (s := 5) tie (by decide)
  rw [readings.1,readings.2] at e
  exact (by decide +kernel : (13 : ZMod 19) ≠ 0) e

assert_kernel_only first
assert_kernel_only second
assert_kernel_only same_pairs
assert_kernel_only readings
assert_kernel_only separated
#print axioms first
#print axioms second
#print axioms separated
end
end TetraStereo.Four.Completion.At19
