import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A sign detectable only at full closure

A shared depth has n+1 digits with an involution on each digit.
A path tests equality of two consecutive digits. The last path can
apply the involution across the seam. Local observations see only
the invariant part of each digit. The weight can encode arbitrary
word tests and multiplicities depending on these observations.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.DepthTwist
open Finset
variable {D V : Type} {n : ℕ}

abbrev Chain (n : ℕ) (D : Type) := Fin (n+1) → D

def Fits (I : Finset (Fin n)) (seam : Bool) (f : D → D) (x : Chain n D) : Prop :=
  (∀ i ∈ I, x i.castSucc = x i.succ) ∧ (seam = true → x 0 = f (x (Fin.last n)))

def flipAfter (j : Fin n) (f : D → D) (x : Chain n D) : Chain n D :=
  fun i => if i.val ≤ j.val then x i else f (x i)

theorem flip_twice (j : Fin n) {f : D → D} (hf : Function.Involutive f) :
    Function.Involutive (flipAfter j f) := by
  intro x
  funext i
  by_cases h : i.val ≤ j.val <;> simp [flipAfter,h,hf (x i)]

theorem flip_fits {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I)
    {f : D → D} (hf : Function.Involutive f) (x : Chain n D) :
    Fits I true id (flipAfter j f x) ↔ Fits I true f x := by
  have last : ¬(Fin.last n).val ≤ j.val := Nat.not_le_of_gt j.isLt
  unfold Fits
  refine and_congr ?_ ?_
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    have hne : i.val ≠ j.val := fun h => hj ((Fin.ext h : i = j) ▸ hi)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [flipAfter, Nat.le_of_lt h, Nat.succ_le_of_lt h]
    · simp [flipAfter, Nat.not_le_of_gt h, Nat.not_le_of_gt (Nat.lt_succ_of_lt h),
        hf.injective.eq_iff]
  · simp only [flipAfter,Fin.val_zero,Nat.zero_le,if_true,if_neg last,id_eq]

variable [Fintype D]

open scoped Classical in
def count (I : Finset (Fin n)) (seam : Bool) (f : D → D) (v : D → V)
    (weight : Chain n V → ℕ) : ℕ :=
  ∑ x : Chain n D, if Fits I seam f x then weight (v ∘ x) else 0

/-- Equality for every observation, even with multiplicity, on any proper set of links. -/
theorem proper_counts (I : Finset (Fin n)) (seam : Bool)
    (missing : seam = false ∨ ∃ j, j ∉ I)
    {f : D → D} (hf : Function.Involutive f) {v : D → V}
    (hv : ∀ d, v (f d) = v d) (weight : Chain n V → ℕ) :
    count I seam f v weight = count I seam id v weight := by
  classical
  cases seam with
  | false =>
    unfold count
    simp [Fits]
  | true =>
    obtain ⟨j,hj⟩ := missing.resolve_left (by decide)
    unfold count
    refine Fintype.sum_equiv (flip_twice j hf).toPerm _ _ ?_
    intro x
    have vis : v ∘ flipAfter j f x = v ∘ x := by
      funext i
      by_cases h : i.val ≤ j.val <;> simp [flipAfter,h,hv]
    change (if Fits I true f x then weight (v ∘ x) else 0) =
      if Fits I true id (flipAfter j f x) then weight (v ∘ flipAfter j f x) else 0
    rw [vis]
    simp only [flip_fits hj hf]

omit [Fintype D] in
/-- Full closure tests the fixed points of the residual involution. -/
theorem full_fits (f : D → D) (x : Chain n D) :
    Fits univ true f x ↔ (∀ i, x i = x 0) ∧ f (x 0) = x 0 := by
  constructor
  · rintro ⟨steps,seam⟩
    have flat : ∀ i, x i = x 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih => exact (steps j (mem_univ _)).symm.trans ih
    exact ⟨flat, (congrArg f (flat (Fin.last n))).symm.trans (seam rfl).symm⟩
  · rintro ⟨h,hf⟩
    exact ⟨fun i _ => (h _).trans (h _).symm, fun _ => by rw [h (Fin.last n),hf]⟩

assert_kernel_only proper_counts
assert_kernel_only full_fits

theorem full_positive (f : D → D) (v : D → V) (weight : Chain n V → ℕ) :
    count univ true f v weight ≠ 0 ↔ ∃ d, f d = d ∧ weight (fun _ => v d) ≠ 0 := by
  classical
  unfold count
  constructor
  · intro h
    by_contra hn
    apply h
    apply sum_eq_zero
    intro x _
    split
    next hx =>
      obtain ⟨hx',fix⟩ := (full_fits f x).mp hx
      have h : v ∘ x = fun _ => v (x 0) := funext fun i => congrArg v (hx' i)
      rw [h]
      exact not_not.mp (fun hne => hn ⟨x 0,fix,hne⟩)
    next => rfl
  · rintro ⟨d,fix,hw⟩
    intro h
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
      (fun _ => d) (mem_univ _)
    have fit : Fits (univ : Finset (Fin n)) true f (fun _ => d) :=
      (full_fits _ _).mpr ⟨fun _ => rfl,fix⟩
    rw [if_pos fit] at hv
    exact hw hv

open scoped Classical in
/-- A uniform-layer block of the path flattening. The two sides of the cut
each see the entire visible digit state. Both require it to be constant. -/
def block (n : ℕ) (f : D → D) (v : D → V) (w : V → ℕ) : Matrix V V ℚ :=
  Matrix.of fun a b => (count univ true f v fun y : Chain n V =>
    if (∀ i, y i = a) ∧ (∀ i, y i = b) then w a else 0 : ℕ)

theorem block_entry (n : ℕ) (f : D → D) (v : D → V)
    {w : V → ℕ} (hw : ∀ a, w a ≠ 0) (a b : V) :
    block n f v w a b ≠ 0 ↔ a = b ∧ ∃ d, f d = d ∧ v d = a := by
  classical
  simp only [block, Matrix.of_apply, Nat.cast_ne_zero]
  rw [full_positive]
  constructor
  · rintro ⟨d,fix,h⟩
    split at h
    next h' => exact ⟨(h'.1 0).symm.trans (h'.2 0), d, fix, h'.1 0⟩
    next => exact (h rfl).elim
  · rintro ⟨rfl,d,fix,rfl⟩
    exact ⟨d,fix,by simp [hw]⟩

theorem block_rank [Fintype V] (n : ℕ) (f : D → D) (v : D → V)
    {w : V → ℕ} (hw : ∀ a, w a ≠ 0) [DecidablePred fun a => ∃ d, f d = d ∧ v d = a] :
    (block n f v w).rank = Fintype.card {a // ∃ d, f d = d ∧ v d = a} := by
  classical
  let m := block n f v w
  have diag : block n f v w = Matrix.diagonal (fun a => m a a) := by
    ext a b
    by_cases e : a = b
    · subst b
      exact (Matrix.diagonal_apply_eq _ _).symm
    rw [Matrix.diagonal_apply_ne _ e]
    exact not_not.mp fun h => e ((block_entry n f v hw a b).mp h).1
  rw [diag,Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => by
    change block n f v w a a ≠ 0 ↔ _
    rw [block_entry n f v hw]
    simp)

abbrev Letters (L : ℕ) := Fin L → Bool
abbrev Signs (L : ℕ) := Fin L → Option Bool

def see {L : ℕ} (d : Signs L) : Letters L := fun i => (d i).isSome
def reverseSign {L : ℕ} (d : Signs L) : Signs L := fun i => (d i).map Bool.not

theorem twice (L : ℕ) : Function.Involutive (@reverseSign L) := by
  intro d
  funext i
  cases h : d i <;> simp [reverseSign,h]

theorem visible (L : ℕ) (d : Signs L) : see (reverseSign d) = see d := by
  funext i
  simp [see,reverseSign]

theorem hidden {L : ℕ} (a : Letters L) :
    (∃ d, reverseSign d = d ∧ see d = a) ↔ a = fun _ => false := by
  constructor
  · rintro ⟨d,h,rfl⟩
    funext i
    have e := congrFun h i
    unfold reverseSign at e
    unfold see
    cases hi : d i with
    | none => rfl
    | some b => cases b <;> simp [hi] at e
  · rintro rfl
    exact ⟨fun _ => none,rfl,rfl⟩

theorem exposed {L : ℕ} (a : Letters L) : ∃ d : Signs L, id d = d ∧ see d = a := by
  refine ⟨fun i => if a i then some true else none,rfl,?_⟩
  funext i
  cases e : a i <;> simp [see,e]

/-- Equal counts for all visible tests after any deletion, but the two
full uniform blocks have ranks one and two to the number of layers. -/
theorem separation (n L : ℕ) {w : Letters L → ℕ} (hw : ∀ a, w a ≠ 0) :
    (∀ (I : Finset (Fin n)) (s : Bool), (s = false ∨ ∃ j, j ∉ I) →
       ∀ weight : Chain n (Letters L) → ℕ,
       count I s reverseSign see weight = count I s id see weight) ∧
    (block n (@reverseSign L) see w).rank = 1 ∧
    (block n (@id (Signs L)) see w).rank = 2 ^ L := by
  classical
  refine ⟨fun I s miss => proper_counts I s miss (twice L) (visible L),?_,?_⟩
  · rw [block_rank n _ _ hw]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight hidden)).trans
      (Fintype.card_subtype_eq _)
  · rw [block_rank n _ _ hw]
    have e := Equiv.subtypeUnivEquiv (@exposed L)
    rw [Fintype.card_congr e]
    simp [Letters]

assert_kernel_only full_positive
assert_kernel_only block_rank
assert_kernel_only separation

end TetraStereo.Combinatorics.Universal.DepthTwist
