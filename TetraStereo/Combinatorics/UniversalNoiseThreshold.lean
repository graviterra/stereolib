import TetraStereo.Combinatorics.UniversalNoiseProjection

/-!
# Exact first radius of ambiguous readings

The first bad radius need not itself be bad. Empty model classes,
zero-width channels, no readings and more faults than channels are allowed.
The radius parameter is always nonnegative.
-/
namespace TetraStereo.Combinatorics.Universal.Noise
open HexagonCage.Runtime Work Cell Energy.Scale Set
variable {α ι σ : Type}


variable (P : Sensor α ι) (t : ℕ) (A B : Formula α)

def common [Fintype ι] (r : ℝ) :=
  0 ≤ r ∧ ∃ z, Explains P t A r z ∧ Explains P t B r z

def Decodes [Fintype ι] (r : ℝ) :=
  ∃ d : (ι → ℝ) → Bool, (∀ z, Explains P t A r z → d z = true) ∧
    (∀ z, Explains P t B r z → d z = false)

theorem decodes_iff [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    Decodes P t A B r ↔ ¬ common P t A B r := by
  classical
  constructor
  · rintro ⟨f,a,b⟩ ⟨_,z,x,y⟩
    exact (by decide : true ≠ false) ((a z x).symm.trans (b z y))
  intro h
  refine ⟨fun z => decide (Explains P t A r z),fun _ h => decide_eq_true h,?_⟩
  exact fun z y => decide_eq_false fun x => h ⟨hr,z,x,y⟩

theorem common_iff [Fintype ι] (r : ℝ) :
    common P t A B r ↔ 0 ≤ r ∧ ∃ a ∈ image P A, ∃ b ∈ image P B,
      ¬ Far t (tol P r) a b := by
  constructor
  · rintro ⟨h,z,⟨a,ha,x⟩,b,hb,y⟩
    exact ⟨h,a,ha,b,hb,(overlap_iff _ _ _ _ (nonnegative P h)).mp ⟨z,x,y⟩⟩
  rintro ⟨h,a,ha,b,hb,n⟩
  obtain ⟨z,x,y⟩ := (overlap_iff _ _ _ _ (nonnegative P h)).mpr n
  exact ⟨h,z,⟨a,ha,x⟩,b,hb,y⟩

theorem fits_mono [Fintype ι] {r s : ℝ} (le : r ≤ s) {a z : ι → ℝ}
    (h : Fits t (tol P r) a z) : Fits t (tol P s) a z := by
  apply le_trans (Finset.card_le_card _) h
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right le (abs_nonneg _)) (Finset.mem_filter.mp hi).2⟩

theorem common_mono [Fintype ι] {r s : ℝ} (le : r ≤ s) (h : common P t A B r) :
    common P t A B s := by
  obtain ⟨h,z,⟨a,ha,x⟩,b,hb,y⟩ := h
  exact ⟨h.trans le,z,⟨a,ha,fits_mono P t le x⟩,b,hb,fits_mono P t le y⟩

variable [DecidableEq α] [DecidableEq ι] (xs : List α) (is : List ι)

def collisionF :=
  (accept P xs is t A).and (accept P xs is t B)

def unsafeF : Formula Unit :=
  (Formula.le 0 (.var ())).and (someF is () (collisionF P t A B xs is))

def threshold :=
  let g := unsafeF P t A B xs is
  (classify g,rootCode g)

variable [Fintype ι] (full : ∀ i, i ∈ xs) (all : ∀ i, i ∈ is) (nd : is.Nodup)
include full all nd

theorem collisionF_iff (r : ℝ) (z : ι → ℝ) :
    (collisionF P t A B xs is).Holds (report z r) ↔
      Explains P t A r z ∧ Explains P t B r z := by
  simp only [collisionF,Formula.Holds,accept_iff P t _ r z all nd full]

theorem unsafeF_iff (r : ℝ) :
    r ∈ ray (unsafeF P t A B xs is) ↔ common P t A B r := by
  simp only [ray,mem_setOf,unsafeF,Formula.Holds,someF_iff _ all,Expr.eval,
    Rat.cast_zero,Nat.cast_zero,common]
  exact and_congr_right fun _ => exists_congr fun z =>
    collisionF_iff P t A B xs is full all nd r z

theorem threshold_spec :
    Choice.Rate.Answer {r | common P t A B r} (threshold P t A B xs is).1
      (threshold P t A B xs is).2 := by
  let g := unsafeF P t A B xs is
  have eq : {r | common P t A B r} = ray g :=
    Set.ext fun r => (unsafeF_iff P t A B xs is full all nd r).symm
  have up : Upward g := by
    intro a b le
    rw [← eq]
    exact common_mono P t A B le
  have hb : BddBelow (ray g) := by
    rw [← eq]
    exact ⟨0,fun _ h => h.1⟩
  rw [eq]
  change Choice.Rate.Answer (ray g) (classify g) (rootCode g)
  cases h : classify g with
  | unreachable => exact (classify_unreachable_iff _).mp h
  | attained =>
    have m := (classify_attained_iff_mem g up hb).mp h
    exact ⟨_,rootCode_spec g up ⟨_,m⟩ hb,(classify_attained_iff g up hb).mp h⟩
  | unattained =>
    have m := (classify_unattained_iff_notMem g up hb).mp h
    exact ⟨_,rootCode_spec g up m.1 hb,(classify_unattained_iff g up hb).mp h⟩

assert_kernel_only decodes_iff
assert_kernel_only common_iff
assert_kernel_only fits_mono
assert_kernel_only common_mono
assert_kernel_only collisionF_iff
assert_kernel_only unsafeF_iff
assert_kernel_only threshold_spec
end TetraStereo.Combinatorics.Universal.Noise
