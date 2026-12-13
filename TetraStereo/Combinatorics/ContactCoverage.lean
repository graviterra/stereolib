import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TetraStereo.Combinatorics.ContactPairs

/-! # Detecting defects from failure of coverage in the code dimension

If every simultaneous choice of ternary representatives has only
good triples, all the chosen lifts of codewords lie in the span of the
chosen pivot lifts. Equal masks are handled by comparing two choices
on a triple through an auxiliary word. A minimum separating coordinate
set supplies the pivots. This gives the pair bound without postulating
the initial defect or uniqueness of any representatives.
-/

namespace TetraStereo.Combinatorics.ContactCoverage

open Finset ContactDefect
open scoped Classical

variable {I : Type*} {V : Submodule ℝ (I → ℝ)} {C : AddSubgroup (Word I)}
  {X : Word I → I → ℤ} {u v : Word I} {x y : I → ℤ}

def Point (V : Submodule ℝ (I → ℝ)) (C : AddSubgroup (Word I)) (x : I → ℤ) :=
  Ternary x ∧ real x ∈ V ∧ mask x ∈ C

def Clean (V : Submodule ℝ (I → ℝ)) (C : AddSubgroup (Word I)) :=
  ∀ X, Lifts V C X → ∀ u ∈ C, ∀ v ∈ C, mask (edge X u v) ∈ C

private theorem twice (u : Word I) : u+u = 0 := by
  funext i
  exact (show ∀ a : ZMod 2, a+a = 0 by decide) (u i)

private theorem point (h : Lifts V C X) (hu : u ∈ C) : Point V C (X u) :=
  ⟨h.tern _ hu,h.mem _ hu,by rw [h.reads _ hu]; exact hu⟩

private theorem mask_neg (x : I → ℤ) : mask (-x) = mask x := by
  have he : mask (-x) + mask x = 0 := by
    funext i
    simp [mask]
    exact (show ∀ z : ZMod 2, z+z = 0 by decide) _
  exact add_right_cancel (he.trans (twice _).symm)

private theorem real_neg (x : I → ℤ) : real (-x) = -real x := by
  funext i
  simp [real]

private theorem neg (hx : Point V C x) : Point V C (-x) := by
  refine ⟨fun i => ?_,by rw [real_neg]; exact V.neg_mem hx.2.1,
    by rw [mask_neg]; exact hx.2.2⟩
  have := hx.1 i
  rw [Pi.neg_apply]
  omega

private theorem replace (h : Lifts V C X) (hx : Point V C x) :
    Lifts V C (Function.update X (mask x) x) := by
  constructor
  · intro w hw
    by_cases e : w = mask x
    · rw [e,Function.update_self]; exact hx.1
    · rw [Function.update_of_ne e]; exact h.tern _ hw
  · intro w hw
    by_cases e : w = mask x
    · rw [e,Function.update_self]; exact hx.2.1
    · rw [Function.update_of_ne e]; exact h.mem _ hw
  · intro w hw
    by_cases e : w = mask x
    · rw [e,Function.update_self]
    · rw [Function.update_of_ne e]; exact h.reads _ hw

private theorem mix (h : Lifts V C X) (clean : Clean V C) (hx : Point V C x)
    (hv : v ∈ C) (nz : v ≠ 0) (ne : v ≠ mask x) :
    ∃ z, Point V C z ∧ 2 • z = x + X v + X (mask x+v) := by
  have h' := replace h hx
  have new : mask x+v ≠ mask x :=
    fun e => nz (add_left_cancel (e.trans (add_zero _).symm))
  obtain ⟨ter,eq⟩ := half h' hx.2.2 hv
  refine ⟨_,⟨ter,half_mem h' hx.2.2 hv,clean _ h' _ hx.2.2 _ hv⟩,?_⟩
  rwa [Function.update_self,Function.update_of_ne ne,Function.update_of_ne new] at eq

def Auxiliary (C : AddSubgroup (Word I)) :=
  ∀ u : Word I, ∃ v ∈ C, v ≠ 0 ∧ v ≠ u

/-- Comparing different choices for a single mask cancels the two
auxiliary lifts and leaves half the difference of the chosen lifts. -/
theorem same_mask (h : Lifts V C X) (clean : Clean V C) (aux : Auxiliary C)
    (hx : Point V C x) (hy : Point V C y) (same : mask x = mask y) :
    ∃ z, Point V C z ∧ 2 • z = x-y := by
  obtain ⟨v,hv,nz,ne⟩ := aux (mask x)
  obtain ⟨a,ha,ea⟩ := mix h clean hx hv nz ne
  obtain ⟨b,hb,eb⟩ := mix h clean hy hv nz (by rwa [← same])
  rw [← same] at eb
  have eq : 2 • (a-b) = x-y := by rw [smul_sub,ea,eb,add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub]
  refine ⟨a-b,⟨fun i => ?_,?_,?_⟩,eq⟩
  · have hi := congrFun eq i
    have h₁ := hx.1 i
    have h₂ := hy.1 i
    simp only [Pi.smul_apply,Pi.sub_apply,nsmul_eq_mul,Nat.cast_ofNat] at hi ⊢
    omega
  · have er : real (a-b) = real a - real b := by funext i; simp [real]
    rw [er]
    exact V.sub_mem ha.2.1 hb.2.1
  · have em : mask (a-b) = mask a - mask b := by funext i; simp [mask]
    rw [em]
    exact C.sub_mem ha.2.2 hb.2.2

/-- Eliminate two nonzero masks, including the case that they coincide. -/
theorem divide (h : Lifts V C X) (clean : Clean V C) (aux : Auxiliary C)
    (hx : Point V C x) (hy : Point V C y) (nx : mask x ≠ 0) (ny : mask y ≠ 0) :
    ∃ b z, Point V C b ∧ Point V C z ∧ mask b = mask x + mask y ∧
      2 • z = x-y+b := by
  by_cases same : mask x = mask y
  · obtain ⟨z,hz,eq⟩ := same_mask h clean aux hx hy same
    have e : X 0 = 0 := by
      funext i
      exact (support (h.tern _ C.zero_mem) i).mp (congrFun (h.reads _ C.zero_mem) i)
    exact ⟨X 0,z,point h C.zero_mem,hz,by rw [h.reads _ C.zero_mem,same,twice],
      by rw [eq,e,add_zero]⟩
  obtain ⟨z,hz,eq⟩ := mix (replace h (neg hy)) clean hx hy.2.2 ny (Ne.symm same)
  have ne : mask x+mask y ≠ mask y :=
    fun e => nx (add_right_cancel (e.trans (zero_add _).symm))
  rw [mask_neg,Function.update_self,Function.update_of_ne ne,← sub_eq_add_neg] at eq
  have add := C.add_mem hx.2.2 hy.2.2
  exact ⟨_,z,point h add,hz,h.reads _ add,eq⟩

def Separates (C : AddSubgroup (Word I)) (B : Finset I) :=
  ∀ u ∈ C, (∀ i ∈ B, u i = 0) → u = 0

structure Pivots (C : AddSubgroup (Word I)) (B : Finset I) (p : B → Word I) : Prop where
  sep : Separates C B
  mem : ∀ i, p i ∈ C
  on : ∀ i, p i i.val = 1
  off : ∀ i, ∀ j ∈ B, j ≠ i.val → p i j = 0

/-- Minimality gives a word supported on each singleton pivot. -/
theorem pivots [Fintype I] (C : AddSubgroup (Word I)) :
    ∃ (B : Finset I) (p : B → Word I), Pivots C B p := by
  let all := univ.powerset.filter (Separates C)
  have full : univ ∈ all := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    fun _ _ e => funext fun i => e i (mem_univ _)⟩
  obtain ⟨B,hB,best⟩ := exists_min_image all Finset.card ⟨_,full⟩
  have sep := (mem_filter.mp hB).2
  have one (i : B) : ∃ u ∈ C, u i.val = 1 ∧ ∀ j ∈ B, j ≠ i.val → u j = 0 := by
    have fail : ¬ Separates C (B.erase i.val) := by
      intro e
      exact (card_erase_lt_of_mem i.property).not_ge
        (best _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),e⟩))
    unfold Separates at fail
    push_neg at fail
    obtain ⟨u,hu,off,nz⟩ := fail
    have active : u i.val ≠ 0 := by
      intro e
      apply nz (sep _ hu ?_)
      intro j hj
      by_cases eq : j = i.val
      · rwa [eq]
      · exact off _ (mem_erase.mpr ⟨eq,hj⟩)
    exact ⟨u,hu,(show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ active,
      fun j hj ne => off j (mem_erase.mpr ⟨ne,hj⟩)⟩
  choose p mem on' off using one
  exact ⟨B,p,sep,mem,on',off⟩

variable {B : Finset I} {p : B → Word I}

theorem systematic (pivot : Pivots C B p) :
    Function.Bijective (fun w : C => fun i : B => w.val i.val) := by
  constructor
  · intro u v eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply pivot.sep _ (C.sub_mem u.property v.property)
    intro i hi
    exact sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩)
  · intro r
    let f := fun i : B => if r i = 0 then (0 : Word I) else p i
    have mem : (∑ i, f i) ∈ C := by
      apply C.sum_mem
      intro i _
      unfold f
      split
      · exact C.zero_mem
      · exact pivot.mem i
    refine ⟨⟨_,mem⟩,?_⟩
    funext i
    change (∑ j, f j) i.val = r i
    rw [sum_apply,sum_eq_single_of_mem i (mem_univ _)]
    · unfold f
      split
      · rename_i e
        exact e.symm
      · rename_i e
        exact (pivot.on i).trans ((show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ e).symm
    · intro j _ ne
      unfold f
      split
      · rfl
      · exact pivot.off j _ i.property (fun h => ne (Subtype.ext h.symm))

theorem size [Fintype C] {k : ℕ} (hk : Fintype.card C = 2^k) (pivot : Pivots C B p) :
    B.card = k := by
  have eq := Fintype.card_congr (Equiv.ofBijective _ (systematic pivot))
  rw [Fintype.card_fun,Fintype.card_coe,ZMod.card,hk] at eq
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) eq.symm

abbrev rows (X : Word I → I → ℤ) (p : B → Word I) (i : B) := real (X (p i))

theorem independent (h : Lifts V C X) (pivot : Pivots C B p) :
    LinearIndependent ℝ (rows X p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  have val := congrFun eq i.val
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at val
  rw [sum_eq_single_of_mem i (mem_univ _)] at val
  · refine (mul_eq_zero.mp val).resolve_right ?_
    intro zero
    have zi : X (p i) i.val = 0 := Int.cast_eq_zero (α := ℝ) |>.mp zero
    have e := (support (h.tern _ (pivot.mem i)) _).mpr zi
    rw [h.reads _ (pivot.mem i),pivot.on] at e
    exact one_ne_zero e
  · intro j _ ne
    have off := pivot.off j _ i.property (fun h => ne (Subtype.ext h.symm))
    have z := (support (h.tern _ (pivot.mem j)) i.val).mp (by rwa [h.reads _ (pivot.mem j)])
    simp [rows,real,z]

private theorem zero_of_mask (hx : Ternary x) (e : mask x = 0) : real x = 0 := by
  funext i
  have z := (support hx i).mp (congrFun e i)
  simp [real,z]

/-- At an active pivot choose the sign matching its current value.
The half-difference and the lift of the remaining mask both vanish
there, so both are available to the induction hypothesis. -/
theorem in_span (h : Lifts V C X) (clean : Clean V C) (aux : Auxiliary C)
    (pivot : Pivots C B p) (hx : Point V C x) :
    real x ∈ Submodule.span ℝ (Set.range (rows X p)) := by
  let S := Submodule.span ℝ (Set.range (rows X p))
  suffices step : ∀ T : Finset I, T ⊆ B → ∀ y, Point V C y →
      (∀ j ∈ B, j ∉ T → y j = 0) → real y ∈ S from
    step B Subset.rfl x hx (fun _ hi no => (no hi).elim)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ y hy off
    have zero := pivot.sep _ hy.2.2 (fun j hj => (support hy.1 j).mpr (off j hj (by simp)))
    rw [zero_of_mask hy.1 zero]
    exact S.zero_mem
  | @insert i T hi ih =>
    intro sub y hy off
    have small : T ⊆ B := fun j hj => sub (mem_insert_of_mem hj)
    have outside (j) (hj : j ∈ B) (out : j ∉ T) (ne : j ≠ i) : y j = 0 :=
      off j hj (by simp [ne,out])
    by_cases yi : y i = 0
    · apply ih small y hy
      intro j hj out
      by_cases eq : j = i
      · rwa [eq]
      · exact outside j hj out eq
    let l : B := ⟨i,sub (mem_insert_self _ _)⟩
    have ha := point h (pivot.mem l)
    have sa : real (X (p l)) ∈ S := Submodule.subset_span ⟨l,rfl⟩
    have ai : X (p l) i ≠ 0 := by
      intro e
      have z := (support ha.1 l.val).mpr e
      rw [h.reads _ (pivot.mem l),pivot.on] at z
      exact one_ne_zero z
    have ao (j) (hj : j ∈ B) (ne : j ≠ i) : X (p l) j = 0 := by
      apply (support ha.1 j).mp
      rw [h.reads _ (pivot.mem l)]
      exact pivot.off l j hj ne
    obtain ⟨a,ta,mem,agree⟩ : ∃ a, Point V C a ∧ real a ∈ S ∧
        ∀ j ∈ B, j ∉ T → a j = y j := by
      by_cases e : X (p l) i = y i
      · refine ⟨_,ha,sa,fun j hj out => ?_⟩
        by_cases ne : j = i
        · rwa [ne]
        · rw [ao j hj ne,outside j hj out ne]
      · refine ⟨_,neg ha,by rw [real_neg]; exact S.neg_mem sa,fun j hj out => ?_⟩
        rw [Pi.neg_apply]
        by_cases ne : j = i
        · rw [ne]
          have := ha.1 i
          have := hy.1 i
          omega
        · rw [ao j hj ne,outside j hj out ne,neg_zero]
    have ai' : a i ≠ 0 := by
      intro e
      exact yi ((agree i l.property hi).symm.trans e)
    have ny : mask y ≠ 0 := fun e => yi ((support hy.1 i).mp (congrFun e i))
    have na : mask a ≠ 0 := fun e => ai' ((support ta.1 i).mp (congrFun e i))
    obtain ⟨b,z,hb,hz,maskEq,eq⟩ := divide h clean aux hy ta ny na
    have bo (j) (hj : j ∈ B) (out : j ∉ T) : b j = 0 := by
      apply (support hb.1 j).mp
      rw [maskEq,Pi.add_apply]
      have e : mask a j = mask y j := by unfold mask; rw [agree j hj out]
      rw [e]
      exact congrFun (twice (mask y)) j
    have sb := ih small b hb bo
    have sz := ih small z hz (fun j hj out => by
      have e := congrFun eq j
      simp only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat,Pi.sub_apply,
        bo j hj out,agree j hj out] at e
      omega)
    have identity : real y = real z + real z + real a - real b := by
      funext j
      have e := congrFun eq j
      simp only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat,Pi.sub_apply] at e
      simp only [real,Pi.add_apply,Pi.sub_apply,← Int.cast_add,← Int.cast_sub]
      exact congrArg (fun n : ℤ => (n : ℝ)) (show y j = z j + z j + a j - b j by omega)
    rw [identity]
    exact S.sub_mem (S.add_mem (S.add_mem sz sz) mem) sb

/-- The chosen lifts always lie in the pivot span under the clean
hypothesis. For a code with at most one nonzero word this is direct. -/
theorem chosen (h : Lifts V C X) (clean : Clean V C) (pivot : Pivots C B p)
    (hu : u ∈ C) : real (X u) ∈ Submodule.span ℝ (Set.range (rows X p)) := by
  by_cases aux : Auxiliary C
  · exact in_span h clean aux pivot (point h hu)
  by_cases z : u = 0
  · rw [zero_of_mask (h.tern _ hu) ((h.reads _ hu).trans z)]
    exact Submodule.zero_mem _
  have exists_active : ∃ i ∈ B, u i ≠ 0 := by
    by_contra! fail
    exact z (pivot.sep u hu fail)
  obtain ⟨i,hi,_⟩ := exists_active
  let j : B := ⟨i,hi⟩
  have nz : p j ≠ 0 := by
    intro e
    have eq := pivot.on j
    rw [e,Pi.zero_apply] at eq
    exact zero_ne_one eq
  have same : u = p j := by
    by_contra ne
    apply aux
    intro w
    by_cases e : w = u
    · exact ⟨p j,pivot.mem j,nz,by rw [e]; exact Ne.symm ne⟩
    · exact ⟨u,hu,z,Ne.symm e⟩
  rw [same]
  exact Submodule.subset_span ⟨j,rfl⟩

/-- Coverage allows extra masks. -/
def Covers (V : Submodule ℝ (I → ℝ)) (C : AddSubgroup (Word I)) :=
  ∀ u ∈ C, ∃ x, Ternary x ∧ real x ∈ V ∧ mask x = u

theorem representatives (cover : Covers V C) : ∃ X, Lifts V C X := by
  choose x hx using cover
  let X := fun u => if hu : u ∈ C then x u hu else 0
  have valid (u) (hu : u ∈ C) : Ternary (X u) ∧ real (X u) ∈ V ∧ mask (X u) = u := by
    simp only [X,dif_pos hu]
    exact hx u hu
  exact ⟨X,fun u hu => (valid u hu).1,fun u hu => (valid u hu).2.1,fun u hu => (valid u hu).2.2⟩

variable [Fintype I] [Fintype C] {k : ℕ}

/-- If no choice produces an initial defect, the given space contains
a covering subspace of exactly the binary dimension. -/
theorem clean_cover (hk : Fintype.card C = 2^k) (cover : Covers V C) (clean : Clean V C) :
    ∃ W : Submodule ℝ (I → ℝ), W ≤ V ∧ Module.finrank ℝ W = k ∧ Covers W C := by
  obtain ⟨B,p,pivot⟩ := pivots C
  obtain ⟨X,h⟩ := representatives cover
  refine ⟨Submodule.span ℝ (Set.range (rows X p)),?_,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h.mem _ (pivot.mem i)
  · rw [finrank_span_eq_card (independent h pivot),Fintype.card_coe,size hk pivot]
  · exact fun u hu => ⟨X u,h.tern _ hu,chosen h clean pivot hu,h.reads _ hu⟩

theorem defect (hk : Fintype.card C = 2^k) (cover : Covers V C)
    (obstruction : ∀ W : Submodule ℝ (I → ℝ), W ≤ V → Module.finrank ℝ W = k → ¬ Covers W C) :
    ∃ Y, Lifts V C Y ∧ ∃ a ∈ C, ∃ b ∈ C, Bad C Y a b := by
  have fail : ¬ Clean V C := by
    intro clean
    obtain ⟨W,sub,dim,ok⟩ := clean_cover hk cover clean
    exact obstruction W sub dim ok
  unfold Clean at fail
  push_neg at fail
  exact fail

/-- No initial defective plane needs to be supplied. -/
theorem exponential (hk : Fintype.card C = 2^k) (cover : Covers V C)
    (obstruction : ∀ W : Submodule ℝ (I → ℝ), W ≤ V → Module.finrank ℝ W = k → ¬ Covers W C)
    {F : Finset (Word I)} (extras : ∀ x, Extra V C x → x ∈ F) :
    2^(k+1) - 2 ≤ F.card.choose 2 := by
  obtain ⟨Y,h,a,ha,b,hb,bad⟩ := defect hk cover obstruction
  exact ContactPairs.exponential hk h extras ha hb bad

theorem threshold (hk : Fintype.card C = 2^k) (rank : 3 ≤ k) (cover : Covers V C)
    (obstruction : ∀ W : Submodule ℝ (I → ℝ), W ≤ V → Module.finrank ℝ W = k → ¬ Covers W C)
    {F : Finset (Word I)} (extras : ∀ x, Extra V C x → x ∈ F) :
    6 ≤ F.card ∧ (F.card = 6 → k = 3) := by
  obtain ⟨Y,h,a,ha,b,hb,bad⟩ := defect hk cover obstruction
  exact ContactPairs.threshold hk rank h extras ha hb bad

assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.same_mask
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.divide
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.pivots
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.systematic
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.size
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.independent
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.in_span
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.chosen
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.representatives
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.clean_cover
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.defect
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.exponential
assert_kernel_only TetraStereo.Combinatorics.ContactCoverage.threshold

end TetraStereo.Combinatorics.ContactCoverage
