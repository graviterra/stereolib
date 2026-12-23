import TetraStereo.Engine.RingRotorSplitBandsSeparated

/-! # A complete ordered listing of level crossings, with no other passages -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

variable {A : Finset ℝ} {u : ℝ → Bool} {δ ε : ℝ}

def Supported (K : Curve) (A : Finset ℝ) (L a b δ d : ℝ) :=
  ∀ w ∈ Icc (a*L) (b*L), slope K w ∈ Icc d (1-d) →
    ∃ i : A, w ∈ Ioo (((i:ℝ)-δ)*L) (((i:ℝ)+δ)*L)

def Traversal (K : Curve) (A : Finset ℝ) (u : ℝ → Bool)
    (L a b δ d ε : ℝ) (R : A → ℝ) :=
  Supported K A L a b δ d ∧
    ∃ X Y : A → ℝ,
      (∀ i : A, Passage K (u i) (((i:ℝ)-δ)*L) (((i:ℝ)+δ)*L) (R i) d ε (X i) (Y i)) ∧
      (∀ i j : A, i < j → Y i < X j) ∧
      {w ∈ Icc (a*L) (b*L) | slope K w = d ∨ slope K w = 1-d} = Set.range X ∪ Set.range Y

theorem threshold_iff (up : Bool) (K : Curve) (x d : ℝ) :
    slope K x = d ∨ slope K x = 1-d ↔
      align up (slope K) x = d ∨ align up (slope K) x = 1-d := by
  cases up
  · simp only [align,Bool.false_eq_true,↓reduceIte]
    constructor <;> rintro (h|h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  · rfl

theorem traversal_of_supported {K : Curve} {L : ℝ} {R : A → ℝ}
    (hs : Spacing A a b δ) (hp : 0 < L) (hd : d < 1/2)
    (hc : Supported K A L a b δ d)
    (hh : ∀ i : A, ∃ x y, Passage K (u i) (((i:ℝ)-δ)*L) (((i:ℝ)+δ)*L) (R i) d ε x y) :
    Traversal K A u L a b δ d ε R := by
  choose X Y h using hh
  refine ⟨hc,X,Y,h,fun i j hij => (h i).right.2.trans_lt
    ((mul_lt_mul_of_pos_right (hs.separated i j hij) hp).trans_le (h j).left.1),?_⟩
  have inside (i : A) : Icc (((i:ℝ)-δ)*L) (((i:ℝ)+δ)*L) ⊆ Icc (a*L) (b*L) :=
    Icc_subset_Icc (mul_le_mul_of_nonneg_right (hs.inside i).1.le hp.le)
      (mul_le_mul_of_nonneg_right (hs.inside i).2.le hp.le)
  ext w
  constructor
  · rintro ⟨hw,he⟩
    obtain ⟨i,hi⟩ := hc w hw (by rcases he with h|h <;> rw [h] <;>
      exact ⟨by linarith,by linarith⟩)
    rcases (threshold_iff (u i) K w d).mp he with h₁|h₁
    · exact .inl ⟨i,((h i).only_left w (Ioo_subset_Icc_self hi) h₁).symm⟩
    exact .inr ⟨i,((h i).only_right w (Ioo_subset_Icc_self hi) h₁).symm⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨inside i (h i).left,(threshold_iff (u i) K _ d).mpr (.inl (h i).lower)⟩
    exact ⟨inside i (h i).right,(threshold_iff (u i) K _ d).mpr (.inr (h i).upper)⟩

assert_kernel_only traversal_of_supported
end TetraStereo.Engine.RingSaddle.Profile.Block
