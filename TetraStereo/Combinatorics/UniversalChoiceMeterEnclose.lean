import TetraStereo.Combinatorics.UniversalChoiceSlice
import TetraStereo.Combinatorics.UniversalChoiceBoxMeter

/-!
# Reconstructing a joint algebraic point from rational boxes

Every finite enclosure refers to the same point. Conversely, checking
each code and intersecting all refinements recovers exactly the record
semantics, even for conflicting repeated labels. The converse is a
statement about all precisions, not a stopping rule for fixed precision.
The arithmetic RAM upper bound is affine in the requested precision.
-/

namespace TetraStereo.Combinatorics.Universal.Choice

open HexagonCage.Runtime Cell

variable {α : Type}

def encloseRecord (r : Record α) (k : ℕ) : List (α × Bracket) :=
  r.map fun a => (a.1,enclose a.2 k)

theorem encloseRecord_tags (r : Record α) (k : ℕ) :
    (encloseRecord r k).map Prod.fst = r.map Prod.fst := by
  simp [encloseRecord,Function.comp_def]

theorem encloseRecord_spec {r : Record α} {x : α → ℝ} (hx : States r x) (k : ℕ) :
    ∀ a ∈ encloseRecord r k, (a.2.1 : ℝ) ≤ x a.1 ∧ x a.1 < (a.2.2 : ℝ) ∧
      a.2.2 - a.2.1 = (1:ℚ) / 2^k := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact enclose_spec (hx b hb) k

theorem enclose_iff (c : RootCode) (x : ℝ) :
    Represents c x ↔ checkCode c = true ∧ ∀ k, InBox x (enclose c k) := by
  constructor
  · intro h
    exact ⟨(checkCode_iff _).mpr ⟨_,h⟩,
      fun k => ⟨(enclose_spec h k).1,(enclose_spec h k).2.1⟩⟩
  rintro ⟨hc,hx⟩
  obtain ⟨y,hy⟩ := (checkCode_iff c).mp hc
  suffices x = y from this.symm ▸ hy
  by_contra ne
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (1/2 : ℝ)^k < |x-y| :=
    exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr ne)) one_half_lt_one
  obtain ⟨l,r,w⟩ := enclose_spec hy k
  obtain ⟨u,v⟩ := hx k
  have he : ((enclose c k).2:ℝ) - (enclose c k).1 = (1/2:ℝ)^k := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,
      div_pow,one_pow] using congrArg (fun q : ℚ => (q:ℝ)) w
  exact hk.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem encloseRecord_iff (r : Record α) (x : α → ℝ) :
    States r x ↔ (∀ a ∈ r, checkCode a.2 = true) ∧
      ∀ k, ∀ b ∈ encloseRecord r k, InBox (x b.1) b.2 := by
  constructor
  · intro h
    refine ⟨fun a ha => ((enclose_iff _ _).mp (h a ha)).1,?_⟩
    intro k b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact ((enclose_iff _ _).mp (h a ha)).2 k
  rintro ⟨valid,all⟩ a ha
  exact (enclose_iff _ _).mpr ⟨valid a ha,
    fun k => all k _ (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

def encloseRecordM (r : Record α) (k : ℕ) :=
  emit r fun a => (encloseM a.2 k).localOp (a.1,·)

def encloseRecordCost (r : Record α) (k : ℕ) :=
  cells r fun a => encloseCost a.2 k + 1

@[simp] theorem encloseRecordM_out (r : Record α) (k : ℕ) :
    (encloseRecordM r k).out = encloseRecord r k := by
  simp only [encloseRecordM,emit,Meter.localOp,encloseM_out,encloseRecord]

theorem encloseRecordM_bound (r : Record α) (k : ℕ) :
    (encloseRecordM r k).steps ≤ encloseRecordCost r k := by
  simp only [encloseRecordM,emit,Meter.localOp,encloseRecordCost,cells]
  induction r with
  | nil => exact le_rfl
  | cons a r ih =>
    simp only [List.map_cons,List.sum_cons]
    have := encloseM_steps a.2 k
    omega

theorem encloseRecordCost_add (r : Record α) (k d : ℕ) :
    encloseRecordCost r (k+d) = encloseRecordCost r k +
      d * (r.map fun a => atQCost (rankQuery a.2.1) + 5).sum := by
  unfold encloseRecordCost cells
  induction r with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,encloseCost_add] at ih ⊢
    omega

assert_kernel_only encloseRecord_tags
assert_kernel_only encloseRecord_spec
assert_kernel_only enclose_iff
assert_kernel_only encloseRecord_iff
assert_kernel_only encloseRecordM_out
assert_kernel_only encloseRecordM_bound
assert_kernel_only encloseRecordCost_add

end TetraStereo.Combinatorics.Universal.Choice
