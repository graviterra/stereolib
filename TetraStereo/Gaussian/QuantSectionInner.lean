import TetraStereo.Gaussian.QuantSectionProfile

/-!
# Graviterra — exact fractional packing duality for polynomial sections

The infimum in POLYNOMIAL-SECTIONS (7) is a maximum on the packing
side, including budgets at which no finite truncation realizes the mass.
This is a pointwise theorem. Simultaneous measurable selection of actual
old summands is a geometric input in the Gaussian application.
-/

noncomputable section
namespace Graviterra.QuantSection
open Finset

variable {F : ℕ → ℝ} {h : ℝ}

/-- Cumulative retained mass C. Each increase has to fit into the
corresponding degree, and all finite chain costs use a single budget. -/
def attainable (F : ℕ → ℝ) (h : ℝ) : Set ℝ :=
  {a | ∃ C : ℕ → ℝ, 0 ≤ C 0 ∧ C 0 ≤ F 0 ∧ Monotone C ∧
    (∀ j, C (j+1) - C j ≤ F (j+1) - F j) ∧
    IsLUB (Set.range C) a ∧ ∀ k, work C k ≤ h}

theorem fractional (m : Monotone F) (nn : 0 ≤ F 0) (a : ℝ) :
    a ∈ attainable F h ↔ 0 ≤ a ∧ Test F a h := by
  constructor
  · rintro ⟨C,h0,le0,mono,step,mass,b⟩
    refine ⟨h0.trans (mass.1 ⟨0,rfl⟩), selection_test mono ?_ mass b⟩
    intro j
    induction j with
    | zero => exact le0
    | succ j ih => linarith only [step j, ih]
  · rintro ⟨ha,t⟩
    refine ⟨cap F a, le_min ha nn, min_le_right _ _, ?_, ?_, cap_lub t, cap_work m t⟩
    · exact fun _ _ le => min_le_min le_rfl (m le)
    intro j
    have hj := m (Nat.le_succ j)
    rcases le_total a (F j) with lo | hi
    · rw [cap, cap, min_eq_left lo, min_eq_left (lo.trans hj), sub_self]
      exact sub_nonneg.mpr hj
    · rw [cap, cap, min_eq_right hi]
      exact sub_le_sub (min_le_right _ _) le_rfl

def bounds (F : ℕ → ℝ) (h : ℝ) : Set ℝ :=
  {b | ∃ n : ℕ, 0 < n ∧ b = (volume F n + h) / n}

theorem test_dual (hh : 0 ≤ h) (a : ℝ) :
    Test F a h ↔ a ∈ lowerBounds (bounds F h) := by
  constructor
  · rintro t _ ⟨n,hn,rfl⟩
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    rw [mul_comm]
    linarith only [t n]
  · intro l n
    rcases n.eq_zero_or_pos with rfl | pos
    · simpa [volume] using hh
    have b := (le_div_iff₀ (Nat.cast_pos.mpr pos : (0 : ℝ) < n)).mp
      (l ⟨n,pos,rfl⟩ : a ≤ (volume F n + h) / n)
    rw [mul_comm] at b
    linarith only [b]

/-- Exact inner profile, with a single optimal selection for all truncations. -/
theorem optimal (m : Monotone F) (nn : 0 ≤ F 0) (hh : 0 ≤ h) :
    IsGreatest (attainable F h) (sInf (bounds F h)) ∧
    IsGLB (bounds F h) (sInf (bounds F h)) := by
  have zero : (0 : ℝ) ∈ lowerBounds (bounds F h) := by
    rintro _ ⟨n,hn,rfl⟩
    have v : 0 ≤ volume F n :=
      sum_nonneg fun j _ => nn.trans (m (Nat.zero_le j))
    exact div_nonneg (add_nonneg v hh) (Nat.cast_nonneg _)
  have glb := isGLB_csInf (show (bounds F h).Nonempty from ⟨_,1,Nat.one_pos,rfl⟩)
    ⟨0,zero⟩
  refine ⟨⟨(fractional m nn _).mpr ⟨glb.2 zero, (test_dual hh _).mpr glb.1⟩, ?_⟩, glb⟩
  intro a ha
  exact glb.2 ((test_dual hh a).mp ((fractional m nn a).mp ha).2)

#print axioms fractional
#print axioms test_dual
#print axioms optimal

end Graviterra.QuantSection
end
