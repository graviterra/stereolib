import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import TetraStereo.Combinatorics.ContactDictionary
import TetraStereo.Combinatorics.ContactSpan

/-! # One integer equation for a triangular dictionary

Project the homogeneous real equations onto the two sign slots per
site. On the sign cube, pivot sites force integral input potentials,
and the triangular gates propagate integrality. Finite separation
then detects the projection by a single integer equation. The final
sign convention is absorbed into the second coefficient at each site.
-/

namespace TetraStereo.Combinatorics.ContactPacking

open Finset ContactGates ContactFeedback ContactXor ContactDictionary ContactSpan

variable {I J P H V : Type*}

private def pin (p : P → ℝ) : Option P → ℝ
  | none => 0
  | some i => p i

private theorem pin_add (p r : P → ℝ) (u : Option P) :
    pin (p+r) u = pin p u + pin r u := by cases u <;> simp [pin]

private theorem pin_smul (c : ℝ) (p : P → ℝ) (u : Option P) :
    pin (c • p) u = c * pin p u := by cases u <;> simp [pin]

def System (q : J → Gate P) (a : I → Site P) (k : I) (F : J → Finset I) (f : I → Bool)
    (z : I × Bool → ℝ) (p : P → ℝ) : Prop :=
  (∀ i, (z (i,false) - z (i,true)) / 2 =
    if f i then pin p (a i).x + pin p (a i).y - z (k,false)
    else pin p (a i).x - pin p (a i).y) ∧
  ∀ j, p (q j).x + p (q j).y + pin p (q j).z - p (q j).out =
    z (k,false) + ∑ i ∈ F j, (z (i,false) + z (i,true)) / 2

private def feasible (q : J → Gate P) (a : I → Site P) (k : I) (F : J → Finset I)
    (f : I → Bool) : Submodule ℝ (I × Bool → ℝ) where
  carrier := {z | ∃ p, System q a k F f z p}
  zero_mem' := by
    have hz (u : Option P) : pin 0 u = 0 := by cases u <;> rfl
    exact ⟨0,by simp [System,hz]⟩
  add_mem' := by
    rintro z w ⟨p,hp,ep⟩ ⟨r,hr,er⟩
    refine ⟨p+r,fun i => ?_,fun j => ?_⟩
    · simp only [Pi.add_apply,pin_add]
      rw [add_sub_add_comm,add_div,hp,hr]
      split <;> ring
    · simp only [Pi.add_apply,pin_add]
      rw [add_add_add_comm (p _) (r _) (p _) (r _),add_add_add_comm
        (p _ + p _) (r _ + r _) (pin p _) (pin r _),add_sub_add_comm,ep,er]
      rw [add_add_add_comm (z (k,false))]
      congr 1
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
  smul_mem' := by
    rintro c z ⟨p,hp,ep⟩
    refine ⟨c • p,fun i => ?_,fun j => ?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,pin_smul]
      rw [← mul_sub,mul_div_assoc,hp]
      split <;> ring
    · simp only [Pi.smul_apply,smul_eq_mul,pin_smul]
      rw [← mul_add,← mul_add,← mul_sub,ep,mul_add,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      ring

def slots (s t : I → ℤ) (u : I × Bool) : ℝ := if u.2 then t u.1 else s u.1

private theorem cast_diff {s t : I → ℤ} (ok : Signs s t) (i : I) :
    (slots s t (i,false) - slots s t (i,true)) / 2 = (D s t i : ℝ) := by
  obtain ⟨hs,ht⟩ := ok i
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> norm_num [slots,D,hs,ht]

private theorem cast_sum {s t : I → ℤ} (ok : Signs s t) (i : I) :
    (slots s t (i,false) + slots s t (i,true)) / 2 = (U s t i : ℝ) := by
  obtain ⟨hs,ht⟩ := ok i
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> norm_num [slots,U,hs,ht]

variable {q : J → Gate P} {a : I → Site P} {k : I} {F : J → Finset I} {f : I → Bool}
  {s t : I → ℤ}

private theorem cast_pin (p : P → ℤ) (u : Option P) :
    pin (fun x => (p x : ℝ)) u = (atEnd p u : ℝ) := by cases u <;> simp [pin,atEnd]

theorem cast_iff (ok : Signs s t) (p : P → ℤ) :
    System q a k F f (slots s t) (fun x => (p x : ℝ)) ↔
      (∀ i, D s t i = diff (a i) (f i) (s k) p) ∧
      Equations F (fun j => residue (q j) p) (s k) s t := by
  have first : slots s t (k,false) = (s k : ℝ) := rfl
  simp only [System,cast_diff ok,cast_sum ok,cast_pin,first,Equations,diff,residue]
  apply and_congr
  · apply forall_congr'
    intro i
    split <;> simp only [← Int.cast_add,← Int.cast_sub,Int.cast_inj]
  · simp only [← Int.cast_sum,← Int.cast_add,← Int.cast_sub,Int.cast_inj]

variable [AddCommGroup V] [Module (ZMod 2) V] {v : P → V} {b : Module.Basis H (ZMod 2) V}

/-- A pivot site reads an input against zero, with either internal flip. -/
def Pivots (T : Dictionary q v b) (a : I → Site P) :=
  ∀ h, ∃ i, (a i).x = some (T.input h) ∧ (a i).y = none

/-- Every feasible real potential on a sign assignment is integral. -/
theorem integral (T : Dictionary q v b) (piv : Pivots T a) (ok : Signs s t)
    {p : P → ℝ} (sys : System q a k F f (slots s t) p) (x : P) :
    ∃ n : ℤ, p x = (n : ℝ) := by
  have first : slots s t (k,false) = (s k : ℝ) := rfl
  suffices ∀ m, ∀ u, T.depth u ≤ m → ∃ n : ℤ, p u = (n : ℝ) from this _ x le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u hu
    rcases T.covers u with ⟨h,rfl⟩ | ⟨j,rfl⟩
    · obtain ⟨i,hx,hy⟩ := piv h
      have eq := sys.1 i
      rw [cast_diff ok,first,hx,hy] at eq
      simp only [pin,add_zero,sub_zero] at eq
      split at eq
      · exact ⟨D s t i + s k,by rw [Int.cast_add,eq,sub_add_cancel]⟩
      · exact ⟨D s t i,eq.symm⟩
    have prev (w) (h : T.depth w < T.depth (q j).out) :=
      ih (T.depth w) (h.trans_le hu) w le_rfl
    obtain ⟨x,hx⟩ := prev _ (T.left j)
    obtain ⟨y,hy⟩ := prev _ (T.right j)
    have third : ∃ z : ℤ, pin p (q j).z = (z : ℝ) := by
      cases hz : (q j).z with
      | none => exact ⟨0,Int.cast_zero.symm⟩
      | some w => exact prev w (T.third j w hz)
    obtain ⟨z,hz⟩ := third
    have eq := sys.2 j
    simp only [cast_sum ok,first] at eq
    refine ⟨x+y+z-(s k + ∑ i ∈ F j, U s t i), ?_⟩
    rw [Int.cast_sub,Int.cast_add,Int.cast_add,Int.cast_add,Int.cast_sum,← hx,← hy,← hz,
      ← eq,sub_sub_cancel]

/-- Projection onto a sign assignment preserves the original integer system. -/
theorem eliminate (T : Dictionary q v b) (piv : Pivots T a) (ok : Signs s t) :
    (∃ p, System q a k F f (slots s t) p) ↔
      ∃ p, (∀ i, D s t i = diff (a i) (f i) (s k) p) ∧
        Equations F (fun j => residue (q j) p) (s k) s t := by
  constructor
  · rintro ⟨p,sys⟩
    choose n hn using integral T piv ok sys
    rw [funext hn] at sys
    exact ⟨n,(cast_iff ok n).mp sys⟩
  · rintro ⟨p,h⟩
    exact ⟨_,(cast_iff ok p).mpr h⟩

private def cube (d : I × Bool → Bool) (u : I × Bool) : ℤ :=
  if d u then 1 else -1

variable [Fintype I]

/-- The scalar equation detects real feasibility on the entire sign
cube. Each site contributes two integer coefficients. -/
theorem project (q : J → Gate P) (a : I → Site P) (k : I) (F : J → Finset I) (f : I → Bool) :
    ∃ α β : I → ℤ, ∀ s t, Signs s t →
      ((∑ i, (s i * α i + t i * β i)) = 0 ↔ ∃ p, System q a k F f (slots s t) p) := by
  classical
  let W := feasible q a k F f
  let Bad := {d : I × Bool → Bool // realLift cube d ∉ W}
  have sub : Submodule.span ℝ (W : Set (I × Bool → ℝ)) ≤ W :=
    Submodule.span_le.mpr (fun _ h => h)
  obtain ⟨probe,hz,avoid⟩ := (separate ℝ (W : Set (I × Bool → ℝ))
    (fun d : Bad => realLift cube d.val)).mpr (fun d h => d.property (sub h))
  obtain ⟨c,hc⟩ := integerize (cube (I := I)) probe
  refine ⟨fun i => c (i,false),fun i => c (i,true),fun s t ok => ?_⟩
  let d := fun u : I × Bool => if u.2 then decide (t u.1 = 1) else decide (s u.1 = 1)
  have left (i) : cube d (i,false) = s i := by
    rcases (ok i).1 with h | h <;> simp [cube,d,h]
  have right (i) : cube d (i,true) = t i := by
    rcases (ok i).2 with h | h <;> simp [cube,d,h]
  have repr : realLift cube d = slots s t := by
    funext u
    rcases u with ⟨i,_|_⟩
    · change (cube d (i,false) : ℝ) = (s i : ℝ)
      rw [left]
    · change (cube d (i,true) : ℝ) = (t i : ℝ)
      rw [right]
  have eq : (∑ u, cube d u * c u) = ∑ i, (s i * c (i,false) + t i * c (i,true)) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool,left,right,add_comm]
  rw [← eq,hc,← repr]
  change probe (realLift cube d) = 0 ↔ realLift cube d ∈ W
  exact ⟨fun h => by_contra fun bad => avoid ⟨d,bad⟩ h,fun h => hz _ h⟩

omit [Fintype I] in
private theorem undo (t : I → ℤ) (f o : I → Bool) : adjust (adjust t f o) f o = t := by
  funext i
  unfold adjust
  split <;> simp

private theorem transfer (α β s t : I → ℤ) (f o : I → Bool) :
    (∑ i, (s i * α i + adjust t f o i * adjust β f o i)) =
      ∑ i, (s i * α i + t i * β i) := by
  apply sum_congr rfl
  intro i _
  unfold adjust
  split <;> simp

/-- Eliminate all auxiliary variables, absorbing the internal flips
and the requested affine offsets into the second coefficients. -/
theorem pack (T : Dictionary q v b) (piv : Pivots T a)
    (k : I) (F : J → Finset I) (f : I → Bool) :
    ∃ α β : I → ℤ, ∀ offset w, Signed q a k F f offset w ↔
      ∃ s t, Encodes w s t ∧ (∑ i, (s i * α i + t i * adjust β f offset i)) = 0 := by
  obtain ⟨α,β,h⟩ := project q a k F f
  refine ⟨α,β,fun offset w => ?_⟩
  constructor
  · rintro ⟨p,s,t,ok,diffEq,gateEq,enc⟩
    refine ⟨s,adjust t f offset,enc,?_⟩
    rw [transfer,h _ _ ok,eliminate T piv ok]
    exact ⟨p,diffEq,gateEq⟩
  · rintro ⟨s,t,enc,eq⟩
    have ok : Signs s (adjust t f offset) := by
      intro i
      refine ⟨(enc i).1,?_⟩
      have ht := (enc i).2.1
      unfold Sign at ht ⊢
      unfold adjust
      split <;> omega
    have cost := transfer α β s (adjust t f offset) f offset
    rw [undo,eq] at cost
    obtain ⟨p,diffEq,gateEq⟩ := (eliminate T piv ok).mp ((h _ _ ok).mp cost.symm)
    exact ⟨p,s,adjust t f offset,ok,diffEq,gateEq,by rwa [undo]⟩

/-- A triangular dictionary with pivots and one spare dependency
gives a single integer equation on exactly two signs per physical site.
One base pair of coefficient vectors serves all affine translates. -/
theorem one_equation [Fintype J] (T : Dictionary q v b) (piv : Pivots T a)
    (C : Option J → Finset I) (nonempty : ∀ u, (C u).Nonempty)
    (apart : ∀ u w, u ≠ w → Disjoint (C u) (C w))
    (zero : ∀ u, ∑ i ∈ C u, siteLabel v (a i) = 0)
    (k : I) (anchor : (a k).y = none) (unused : ∀ u, k ∉ C u) :
    ∃ α β : I → ℤ, ∀ offset w, Affine v a offset w ↔
      ∃ s t, Encodes w s t ∧
        (∑ i, (s i * α i + t i * (if offset i then -β i else β i))) = 0 := by
  obtain ⟨F,f,_,_,_,iff⟩ := ContactDictionary.compile T a C nonempty apart zero k anchor unused
  obtain ⟨α,β,h⟩ := pack T piv k F f
  let γ := fun i => if f i then -β i else β i
  refine ⟨α,γ,fun offset w => ?_⟩
  have adj (i) : adjust β f offset i = if offset i then -γ i else γ i := by
    cases hf : f i <;> cases ho : offset i <;> simp [adjust,γ,hf,ho]
  rw [iff,h]
  simp only [adj]

assert_kernel_only TetraStereo.Combinatorics.ContactPacking.cast_iff
assert_kernel_only TetraStereo.Combinatorics.ContactPacking.integral
assert_kernel_only TetraStereo.Combinatorics.ContactPacking.eliminate
assert_kernel_only TetraStereo.Combinatorics.ContactPacking.project
assert_kernel_only TetraStereo.Combinatorics.ContactPacking.pack
assert_kernel_only TetraStereo.Combinatorics.ContactPacking.one_equation

end TetraStereo.Combinatorics.ContactPacking
