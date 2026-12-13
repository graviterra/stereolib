import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-! # Parity of products of marked signs

Represent a binary vector by its support. Addition is symmetric
difference and coordinatewise multiplication is intersection. A family
containing the full support and closed under at least one of intersection
or union for each pair generates exactly the supports constant on its
inseparability classes. A product of signs is invariant precisely when
each class supplies an even number of factors, including repetitions.
-/

namespace TetraStereo.Combinatorics.HandParity

open Finset
open scoped symmDiff

variable {I : Type*} [DecidableEq I] {F : Set (Finset I)} {A B : Finset I}

/-- The binary linear span of a family of supports. -/
inductive Generated (F : Set (Finset I)) : Finset I → Prop where
  | zero : Generated F ∅
  | single {A} : A ∈ F → Generated F A
  | add {A B} : Generated F A → Generated F B → Generated F (A ∆ B)

def Uncrosses (F : Set (Finset I)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F ∨ A ∪ B ∈ F

def Together (F : Set (Finset I)) (i j : I) : Prop :=
  ∀ A ∈ F, i ∈ A ↔ j ∈ A

def ConstantOnClasses (F : Set (Finset I)) (A : Finset I) : Prop :=
  ∀ i j, Together F i j → (i ∈ A ↔ j ∈ A)

/-- A union witness supplies the intersection by adding the two inputs
and their union. Distributivity then extends closure to the span. -/
theorem generated_inter (uncross : Uncrosses F) (ha : Generated F A) (hb : Generated F B) :
    Generated F (A ∩ B) := by
  induction ha with
  | zero => simpa using (Generated.zero (F := F))
  | @single S hs =>
    induction hb with
    | zero => simpa using (Generated.zero (F := F))
    | @single T ht =>
      rcases uncross S hs T ht with meet | join
      · exact .single meet
      · have eq : S ∩ T = (S ∆ T) ∆ (S ∪ T) := by
          ext i
          by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp [mem_symmDiff, h, k]
        rw [eq]
        exact .add (.add (.single hs) (.single ht)) (.single join)
    | @add T U _ _ t u =>
      rw [show S ∩ (T ∆ U) = (S ∩ T) ∆ (S ∩ U) from inf_symmDiff_distrib_left S T U]
      exact .add t u
  | @add S T _ _ s t =>
    rw [show (S ∆ T) ∩ B = (S ∩ B) ∆ (T ∩ B) from inf_symmDiff_distrib_right S T B]
    exact .add s t

theorem generated_union (uncross : Uncrosses F) (ha : Generated F A) (hb : Generated F B) :
    Generated F (A ∪ B) := by
  rw [show A ∪ B = (A ∆ B) ∆ (A ∩ B) from (symmDiff_symmDiff_inf A B).symm]
  exact .add (.add ha hb) (generated_inter uncross ha hb)

theorem generated_constant (ha : Generated F A) : ConstantOnClasses F A := by
  intro i j same
  induction ha with
  | zero => simp
  | single h => exact same _ h
  | add _ _ h k => simp only [mem_symmDiff, h, k]

variable [Fintype I]

/-- The class of i consists of marks with the same membership profile. -/
noncomputable def block (F : Set (Finset I)) (i : I) : Finset I := by
  classical
  exact univ.filter (Together F i)

omit [DecidableEq I] in
theorem mem_block {i j : I} : j ∈ block F i ↔ Together F i j := by
  classical
  simp [block]

theorem generated_compl (whole : univ ∈ F) (ha : Generated F A) : Generated F Aᶜ := by
  have eq : Aᶜ = univ ∆ A := by ext i; simp [mem_symmDiff]
  rw [eq]
  exact .add (.single whole) ha

/-- Intersect one test for each mark distinguishable from i. Complement
the test first if necessary so it retains i. -/
theorem generated_block (whole : univ ∈ F) (uncross : Uncrosses F) (i : I) :
    Generated F (block F i) := by
  classical
  have test (j) : ∃ T, Generated F T ∧ i ∈ T ∧ (j ∈ T → Together F i j) := by
    by_cases same : Together F i j
    · exact ⟨univ, .single whole, mem_univ i, fun _ => same⟩
    unfold Together at same
    push Not at same
    obtain ⟨T, ht, diff⟩ := same
    rcases diff with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact ⟨T, .single ht, hi, fun h => (hj h).elim⟩
    · exact ⟨Tᶜ, generated_compl whole (.single ht), mem_compl.mpr hi,
        fun h => (mem_compl.mp h hj).elim⟩
  have shrink (S : Finset I) : ∃ T, Generated F T ∧ i ∈ T ∧
      ∀ j ∈ S, j ∈ T → Together F i j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨univ, .single whole, mem_univ i, by simp⟩
    | @insert j S _ ih =>
      obtain ⟨T, ht, it, old⟩ := ih
      obtain ⟨U, hu, iu, new⟩ := test j
      refine ⟨T ∩ U, generated_inter uncross ht hu, mem_inter.mpr ⟨it, iu⟩, ?_⟩
      intro k hk h
      rcases mem_insert.mp hk with rfl | hks
      · exact new (mem_inter.mp h).2
      · exact old k hks (mem_inter.mp h).1
  obtain ⟨T, ht, it, inside⟩ := shrink univ
  have eq : T = block F i := by
    ext j
    rw [mem_block]
    exact ⟨inside j (mem_univ _), fun same => (generated_constant ht i j same).mp it⟩
  exact eq ▸ ht

/-- Any property closed under binary addition and holding for the
empty support and each block holds on every union of whole blocks. -/
private theorem build_from_blocks (P : Finset I → Prop) (zero : P ∅)
    (add : ∀ S T, P S → P T → P (S ∆ T)) (blocks : ∀ i, P (block F i))
    (fixed : ConstantOnClasses F A) : P A := by
  induction A using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact zero
    have mem : i ∈ block F i := mem_block.mpr (fun _ _ => Iff.rfl)
    have sub : block F i ⊆ S := fun j hj => (fixed i j (mem_block.mp hj)).mp hi
    have rest : ConstantOnClasses F (S \ block F i) := by
      intro j k same
      have eq : Together F i j ↔ Together F i k :=
        ⟨fun ij T ht => (ij T ht).trans (same T ht),
          fun ik T ht => (ik T ht).trans (same T ht).symm⟩
      simp only [mem_sdiff, fixed j k same, mem_block, eq]
    have result := add _ _ (ih _ (sdiff_ssubset sub ⟨i, mem⟩) rest) (blocks i)
    rwa [Finset.symmDiff_eq_union sdiff_disjoint, sdiff_union_of_subset sub] at result

/-- Exact span classification over the binary field, in support notation. -/
theorem generated_iff_constant (whole : univ ∈ F) (uncross : Uncrosses F) :
    Generated F A ↔ ConstantOnClasses F A :=
  ⟨generated_constant, build_from_blocks (Generated F) .zero
    (fun _ _ => Generated.add) (generated_block whole uncross)⟩

section Products

variable {J : Type*} [Fintype J]

/-- One factor for each occurrence, with repetitions allowed by m.
This is the ratio of the sign product after a flip to the product before it. -/
def multiplier (m : J → I) (S : Finset I) : ℤ :=
  ∏ j, if m j ∈ S then -1 else 1

omit [Fintype I] in
theorem multiplier_add (m : J → I) (S T : Finset I) :
    multiplier m (S ∆ T) = multiplier m S * multiplier m T := by
  unfold multiplier
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases s : m j ∈ S <;> by_cases t : m j ∈ T <;> simp [mem_symmDiff, s, t]

omit [Fintype I] in
theorem multiplier_eq_one (m : J → I) (S : Finset I) :
    multiplier m S = 1 ↔ Even #((univ : Finset J).filter fun j => m j ∈ S) := by
  unfold multiplier
  rw [← Finset.prod_filter, prod_const]
  exact neg_one_pow_eq_one_iff_even (R := ℤ) (by decide)

/-- A product is invariant under every allowed flip precisely when
each inseparability class contributes an even number of occurrences. -/
theorem invariant_iff_even (whole : univ ∈ F) (uncross : Uncrosses F) (m : J → I) :
    (∀ S ∈ F, multiplier m S = 1) ↔
      ∀ i, Even #((univ : Finset J).filter fun j => m j ∈ block F i) := by
  have add (S T) (s : multiplier m S = 1) (t : multiplier m T = 1) :
      multiplier m (S ∆ T) = 1 := by rw [multiplier_add, s, t, one_mul]
  have zero : multiplier m ∅ = 1 := by simp [multiplier]
  constructor
  · intro invariant i
    apply (multiplier_eq_one _ _).mp
    have span (S) (h : Generated F S) : multiplier m S = 1 := by
      induction h with
      | zero => exact zero
      | single h => exact invariant _ h
      | add _ _ s t => exact add _ _ s t
    exact span _ (generated_block whole uncross i)
  · intro even S hs
    exact build_from_blocks (fun T => multiplier m T = 1) zero add
      (fun i => (multiplier_eq_one _ _).mpr (even i)) (generated_constant (.single hs))

/-- The product before and after flipping the indicated factors agrees
for every initial assignment of signs precisely under classwise parity. -/
theorem product_iff_even (whole : univ ∈ F) (uncross : Uncrosses F) (m : J → I) :
    (∀ S ∈ F, ∀ s : I → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
      (∏ j, if m j ∈ S then -s (m j) else s (m j)) = ∏ j, s (m j)) ↔
      ∀ i, Even #((univ : Finset J).filter fun j => m j ∈ block F i) := by
  rw [← invariant_iff_even whole uncross]
  constructor
  · intro fixed S hs
    simpa [multiplier] using fixed S hs (fun _ => 1) (fun _ => .inl rfl)
  · intro fixed S hs s _
    calc
      _ = multiplier m S * ∏ j, s (m j) := by
        unfold multiplier
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro j _
        by_cases h : m j ∈ S <;> simp [h]
      _ = _ := by rw [fixed S hs, one_mul]

end Products

omit [Fintype I] in
/-- Sublevel sets of any submodular cost meet the pairwise condition. -/
theorem uncrosses_of_submodular (cost : Finset I → ℕ) (k : ℕ)
    (submodular : ∀ S T, cost (S ∩ T) + cost (S ∪ T) ≤ cost S + cost T) :
    Uncrosses {S | cost S ≤ k} := by
  intro S hs T ht
  change cost S ≤ k at hs
  change cost T ≤ k at ht
  change cost (S ∩ T) ≤ k ∨ cost (S ∪ T) ≤ k
  have bound := submodular S T
  omega

assert_kernel_only TetraStereo.Combinatorics.HandParity.generated_inter
assert_kernel_only TetraStereo.Combinatorics.HandParity.generated_union
assert_kernel_only TetraStereo.Combinatorics.HandParity.generated_constant
assert_kernel_only TetraStereo.Combinatorics.HandParity.mem_block
assert_kernel_only TetraStereo.Combinatorics.HandParity.generated_compl
assert_kernel_only TetraStereo.Combinatorics.HandParity.generated_block
assert_kernel_only TetraStereo.Combinatorics.HandParity.generated_iff_constant
assert_kernel_only TetraStereo.Combinatorics.HandParity.multiplier_add
assert_kernel_only TetraStereo.Combinatorics.HandParity.multiplier_eq_one
assert_kernel_only TetraStereo.Combinatorics.HandParity.invariant_iff_even
assert_kernel_only TetraStereo.Combinatorics.HandParity.product_iff_even
assert_kernel_only TetraStereo.Combinatorics.HandParity.uncrosses_of_submodular

end TetraStereo.Combinatorics.HandParity
