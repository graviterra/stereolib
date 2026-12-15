import TetraStereo.Combinatorics.UniversalGaugeLogic

/-! # One matrix closure solves all error thresholds

The order operations may compare implicit costs, including square-root
differences. No infinity sentinel is needed. Reflexivity is added after
thresholding. Repeated or permuted pivot lists work if they cover.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

structure Ops (W : Type) where
  zero : W
  le : W → W → Bool

structure Interprets (o : Ops W) (val : W → ℝ) : Prop where
  zero : val o.zero = 0
  le : ∀ a b, o.le a b = true ↔ val a ≤ val b

def Ops.hi (o : Ops W) (a b : W) := if o.le a b then b else a
def Ops.lo (o : Ops W) (a b : W) := if o.le a b then a else b

abbrev Grid (A W : Type) := A → A → W

variable {o : Ops W} {val : W → ℝ}

theorem Interprets.hi (h : Interprets o val) (a b : W) :
    val (o.hi a b) = max (val a) (val b) := by
  unfold Ops.hi
  simp only [h.le]
  split
  · exact (max_eq_right ‹_›).symm
  exact (max_eq_left (le_of_not_ge ‹_›)).symm

theorem Interprets.lo (h : Interprets o val) (a b : W) :
    val (o.lo a b) = min (val a) (val b) := by
  unfold Ops.lo
  simp only [h.le]
  split
  · exact (min_eq_left ‹_›).symm
  exact (min_eq_right (le_of_not_ge ‹_›)).symm

def pivot (o : Ops W) (D : Grid A W) (k : A) : Grid A W := fun a b =>
  o.hi (D a b) (o.lo (D a k) (D k b))

def close (o : Ops W) (D : Grid A W) (ks : List A) := ks.foldl (pivot o) D

def Arc (val : W → ℝ) (ε : ℝ) (D : Grid A W) (a b : A) := ε < val (D a b)

variable {D : Grid A W} {ks : List A} {ε : ℝ}

theorem arc_pivot (h : Interprets o val) (D : Grid A W) (k a b : A) :
    Arc val ε (pivot o D k) a b ↔ Arc val ε D a b ∨
      Arc val ε D a k ∧ Arc val ε D k b := by
  simp only [Arc,pivot,h.hi,h.lo,lt_max_iff,lt_min_iff]

def Through (E : A → A → Prop) (a : A) := ∀ u v, E u a → E a v → E u v

theorem through_pivot (h : Interprets o val) (a k : A)
    (ready : a = k ∨ Through (Arc val ε D) a) :
    Through (Arc val ε (pivot o D k)) a := by
  intro u v x y
  rw [arc_pivot h] at x y ⊢
  rcases ready with rfl|step
  · exact .inr ⟨x.elim id And.left,y.elim id And.right⟩
  rcases x with l|⟨l,q⟩ <;> rcases y with r|⟨p,r⟩
  · exact .inl (step _ _ l r)
  · exact .inr ⟨step _ _ l p,r⟩
  · exact .inr ⟨l,step _ _ q r⟩
  exact .inr ⟨l,r⟩

theorem through_close (h : Interprets o val) (a : A)
    (known : a ∈ ks ∨ Through (Arc val ε D) a) :
    Through (Arc val ε (close o D ks)) a := by
  induction ks generalizing D with
  | nil => exact known.resolve_left (List.not_mem_nil)
  | cons k ks ih =>
    apply ih
    rw [List.mem_cons] at known
    rcases known with (e|e)|e
    · exact .inr (through_pivot h a k (.inl e))
    · exact .inl e
    exact .inr (through_pivot h a k (.inr e))

theorem close_sound (h : Interprets o val) (u v : A) (r : Arc val ε (close o D ks) u v) :
    ReflTransGen (Arc val ε D) u v := by
  induction ks generalizing D with
  | nil => exact .single r
  | cons k ks ih =>
    have go {a b} (e : Arc val ε (pivot o D k) a b) : ReflTransGen (Arc val ε D) a b := by
      rcases (arc_pivot h D k a b).mp e with direct|⟨first,last⟩
      · exact .single direct
      exact .tail (.single first) last
    have path := ih (D := pivot o D k) r
    clear r ih
    induction path with
    | refl => exact .refl
    | tail _ e rec => exact rec.trans (go e)

theorem close_extends (h : Interprets o val) (ks : List A)
    (u v : A) (r : Arc val ε D u v) : Arc val ε (close o D ks) u v := by
  induction ks generalizing D with
  | nil => exact r
  | cons k ks ih => exact ih ((arc_pivot h D k u v).mpr (.inl r))

theorem close_iff (h : Interprets o val) (cover : ∀ k, k ∈ ks) (u v : A) :
    u = v ∨ Arc val ε (close o D ks) u v ↔ ReflTransGen (Arc val ε D) u v := by
  constructor
  · rintro (rfl | e)
    · exact .refl
    exact close_sound h _ _ e
  intro path
  induction path with
  | refl => exact .inl rfl
  | @tail a b _ e ih =>
    have last := close_extends h ks _ _ e
    rcases ih with rfl | r
    · exact .inr last
    exact .inr (through_close h a (.inl (cover a)) _ _ r last)

assert_kernel_only through_close
assert_kernel_only close_sound
assert_kernel_only close_iff

end TetraStereo.Combinatorics.UniversalStereo.Gauge
