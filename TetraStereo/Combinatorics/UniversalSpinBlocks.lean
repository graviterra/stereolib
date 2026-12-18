import TetraStereo.Combinatorics.UniversalSpinQuotientBase

/-!
# Marked bipartite blocks

Two reserve blocks have independent parity columns. A fixed double star
connects each remaining block except possibly the singleton zero block,
whose sole edge can move. Equality across that missing block follows by
cancellation over the whole permutation. Thus the proof also covers
permutations moving the zero block, with no connectivity axiom there.
-/

noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Lattice
open Equiv Finset

abbrev Block (I P : Type) := (I ⊕ P) ⊕ Bool

/-- The two reserve selectors, extended by zero over all marked blocks. -/
def reserve {I P : Type} (t : Bool → ZMod 2) : Block I P → ZMod 2 :=
  Sum.elim (fun _ => 0) t

/-- Vertex labels partition the two sides. The fixed graph may contain
extra edges within blocks. At most one block lacks a fixed double star,
and its two marked endpoints must be its only vertices. -/
structure Blocks (I P X Y : Type) [Fintype X] [Fintype Y] where
  left : X → Block I P
  right : Y → Block I P
  markL : Block I P → X
  markR : Block I P → Y
  labL : ∀ t, left (markL t) = t
  labR : ∀ t, right (markR t) = t
  fixed : X → Y → Prop
  within : ∀ x y, fixed x y → left x = right y
  missing : Block I P → Prop
  unique : ∀ a b, missing a → missing b → a = b
  keep : ∀ b, ¬missing (.inr b)
  soleL : ∀ x, missing (left x) → markL (left x) = x
  soleR : ∀ y, missing (right y) → markR (right y) = y
  stars : ∀ t, ¬missing t → ∃ x y, fixed x y ∧
    (∀ i, left i = t → fixed i y) ∧ (∀ j, right j = t → fixed x j)
  parityL : ∀ t, (∑ x, reserve t (left x)) = t false
  parityR : ∀ t, (∑ y, reserve t (right y)) = t true

namespace Blocks
variable {I P X Y : Type} [Fintype X] [Fintype Y]
    (B : Blocks I P X Y) (g : Perm I)

def leftPoint : X := B.markL (.inr false)
def rightPoint : Y := B.markR (.inr true)

def move (P : Type) (g : Perm I) : Perm (I ⊕ P) := Equiv.sumCongr g (Equiv.refl P)

/-- The physical marks are rewired, while padding marks stay in place. -/
def edges (x : X) (y : Y) : Prop := B.fixed x y ∨
  ∃ i : I ⊕ P, x = B.markL (.inl i) ∧ y = B.markR (.inl (move P g i))

theorem left_total (x : X) : ∃ y, B.edges g x y := by
  by_cases h : B.missing (B.left x)
  · have e := B.soleL x h
    cases hx : B.left x with
    | inr b => exact (B.keep b (hx ▸ h)).elim
    | inl i =>
      rw [hx] at e
      exact ⟨_,Or.inr ⟨i,e.symm,rfl⟩⟩
  · obtain ⟨_,y,_,hx,_⟩ := B.stars _ h
    exact ⟨y,Or.inl (hx x rfl)⟩

theorem right_total (y : Y) : ∃ x, B.edges g x y := by
  by_cases h : B.missing (B.right y)
  · have e := B.soleR y h
    cases hy : B.right y with
    | inr b => exact (B.keep b (hy ▸ h)).elim
    | inl i =>
      rw [hy] at e
      obtain ⟨j,hj⟩ := (move P g).surjective i
      exact ⟨_,Or.inr ⟨j,rfl,by rw [hj,e]⟩⟩
  · obtain ⟨x,_,_,_,hy⟩ := B.stars _ h
    exact ⟨x,Or.inl (hy y rfl)⟩

variable {g} (c : Code (B.edges g))

private theorem hub {a : Block I P} (h : ¬B.missing a)
    {i j} (hi : B.left i = a) (hj : B.right j = a) : c.val.1 i = c.val.2 j := by
  obtain ⟨x,y,xy,hx,hy⟩ := B.stars _ h
  exact (c.property.1 _ _ (.inl (hx i hi))).trans
    ((c.property.1 _ _ (.inl xy)).symm.trans (c.property.1 _ _ (.inl (hy j hj))))

variable [Fintype I] [Fintype P]

/-- Even without a fixed edge at the zero block, the sum over left marks
equals the sum over right marks. Cancel all the other equalities. -/
theorem match_marks (t : Block I P) :
    c.val.1 (B.markL t) = c.val.2 (B.markR t) := by
  classical
  by_cases h : B.missing t
  · cases t with
    | inr b => exact (B.keep b h).elim
    | inl a =>
      let l := fun i : I ⊕ P => c.val.1 (B.markL (.inl i))
      let r := fun i : I ⊕ P => c.val.2 (B.markR (.inl i))
      have all : ∑ i, l i = ∑ i, r i := calc
        _ = ∑ i, r (move P g i) := sum_congr rfl fun i _ =>
          c.property.1 _ _ (.inr ⟨i,rfl,rfl⟩)
        _ = _ := Equiv.sum_comp (move P g) r
      have partialSum : ∑ i ∈ univ.erase a, l i = ∑ i ∈ univ.erase a, r i := by
        refine sum_congr rfl fun i hi => B.hub c ?_ (B.labL _) (B.labR _)
        exact fun hm => (mem_erase.mp hi).1 (Sum.inl.inj (B.unique _ _ hm h))
      rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ r (mem_univ a),
        partialSum] at all
      exact add_left_cancel all
  · exact B.hub c h (B.labL t) (B.labR t)

def labels (t : Block I P) := c.val.1 (B.markL t)

theorem labelL (x : X) : B.labels c (B.left x) = c.val.1 x := by
  by_cases h : B.missing (B.left x)
  · unfold labels
    rw [B.soleL x h]
  · exact (B.match_marks c _).trans (B.hub c h rfl (B.labR _)).symm

theorem labelR (y : Y) : B.labels c (B.right y) = c.val.2 y := by
  by_cases h : B.missing (B.right y)
  · exact (B.match_marks c _).trans (congrArg _ (B.soleR y h))
  · exact B.hub c h (B.labL _) rfl

theorem rewired_eq (i : I ⊕ P) :
    B.labels c (.inl i) = B.labels c (.inl (move P g i)) :=
  (c.property.1 _ _ (.inr ⟨i,rfl,rfl⟩)).trans (B.match_marks c _).symm

def bit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z ≠ 0)
  left_inv := by decide
  right_inv := by decide

abbrev Payload (P : Type) (g : Perm I) :=
  {x : I → Bool // x ∘ (g⁻¹ : Perm I) = x} × (P → Bool)

/-- Read the physical and padding marks on the left. -/
def decode : Payload P g := by
  let x := fun i => bit.symm (B.labels c (.inl (.inl i)))
  refine (⟨x,?_⟩,fun j => bit.symm (B.labels c (.inl (.inr j))))
  funext i
  have h := B.rewired_eq c (.inl (g⁻¹ i))
  change B.labels c (.inl (.inl (g⁻¹ i))) =
    B.labels c (.inl (.inl (g (g⁻¹ i)))) at h
  rw [show g (g⁻¹ i) = i from g.apply_symm_apply i] at h
  exact congrArg bit.symm h

/-- Set the two reserved labels temporarily to zero. -/
def raw (w : Payload P g) : Block I P → ZMod 2 :=
  Sum.elim (Sum.elim (fun i => bit (w.1.val i)) (fun j => bit (w.2 j))) (fun _ => 0)

/-- The reserve columns are the two unit vectors, so the unique correction
is the negative of the two raw sums. -/
def correction (w : Payload P g) : Bool → ZMod 2
  | false => -(∑ x, raw w (B.left x))
  | true => -(∑ y, raw w (B.right y))

def fill (w : Payload P g) (t : Block I P) : ZMod 2 :=
  raw w t + reserve (B.correction w) t

def encode (w : Payload P g) : Code (B.edges g) := by
  refine ⟨(B.fill w ∘ B.left,B.fill w ∘ B.right),?_,?_,?_⟩
  · intro i j h
    rcases h with h|⟨k,rfl,rfl⟩
    · exact congrArg (B.fill w) (B.within i j h)
    · simp only [Function.comp_apply, B.labL, B.labR]
      cases k with
      | inr _ => rfl
      | inl i =>
        have e := congrFun w.1.property (g i)
        simp only [Function.comp_apply,show g⁻¹ (g i) = i from g.symm_apply_apply i] at e
        change bit (w.1.val i) + 0 = bit (w.1.val (g i)) + 0
        rw [e]
  · simp only [Function.comp_apply, fill, sum_add_distrib, B.parityL, correction,
      add_neg_cancel]
  · simp only [Function.comp_apply, fill, sum_add_distrib, B.parityR, correction,
      add_neg_cancel]

theorem restore : B.fill (B.decode c) = B.labels c := by
  let t := fun b => B.labels c (.inr b)
  have h (u : Block I P) : B.labels c u = raw (B.decode c) u + reserve t u := by
    rcases u with (i|j)|b
    · exact (show bit (bit.symm (B.labels c (.inl (.inl i)))) + 0 =
        B.labels c (.inl (.inl i)) by rw [bit.apply_symm_apply,add_zero]).symm
    · exact (show bit (bit.symm (B.labels c (.inl (.inr j)))) + 0 =
        B.labels c (.inl (.inr j)) by rw [bit.apply_symm_apply,add_zero]).symm
    · exact (zero_add (t b)).symm
  have ht : B.correction (B.decode c) = t := by
    funext b
    cases b
    · have hz : ∑ x, B.labels c (B.left x) = 0 := by
        simp only [B.labelL]
        exact c.property.2.1
      simp only [h, sum_add_distrib, B.parityL] at hz
      exact (eq_neg_of_add_eq_zero_right hz).symm
    · have hz : ∑ y, B.labels c (B.right y) = 0 := by
        simp only [B.labelR]
        exact c.property.2.2
      simp only [h, sum_add_distrib, B.parityR] at hz
      exact (eq_neg_of_add_eq_zero_right hz).symm
  funext u
  unfold fill
  rw [ht]
  exact (h u).symm

/-- The graph code itself, without an assumed identification of its
components, is equivalent to fixed bits and free padding. -/
def codeEquiv (g : Perm I) : Code (B.edges g) ≃ Payload P g where
  toFun c := B.decode c
  invFun := B.encode
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · funext x
      change B.fill (B.decode c) (B.left x) = c.val.1 x
      rw [B.restore, B.labelL]
    · funext y
      change B.fill (B.decode c) (B.right y) = c.val.2 y
      rw [B.restore, B.labelR]
  right_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change bit.symm (B.fill w (B.left (B.markL (.inl (.inl i))))) = w.1.val i
      rw [B.labL]
      change bit.symm (bit (w.1.val i) + 0) = _
      rw [add_zero,bit.symm_apply_apply]
    · funext j
      change bit.symm (B.fill w (B.left (B.markL (.inl (.inr j))))) = w.2 j
      rw [B.labL]
      change bit.symm (bit (w.2 j) + 0) = _
      rw [add_zero,bit.symm_apply_apply]

assert_kernel_only left_total
assert_kernel_only right_total
assert_kernel_only match_marks
assert_kernel_only codeEquiv

/-- A concrete realization for arbitrary finite site and padding types.
Each moving block is a 2-by-2 double star with a marked fourth edge.
The two reserves are 1-by-2 and 2-by-1. No extremal size claim is used. -/
abbrev Sites (I P : Type) := ((I ⊕ P) × Bool) ⊕ (Unit ⊕ Bool)

def side (s : Bool) : Sites I P → Block I P
  | .inl (i,_) => .inl i
  | .inr (.inl _) => .inr s
  | .inr (.inr _) => .inr (!s)

def pin (s mark : Bool) : Block I P → Sites I P
  | .inl i => .inl (i,mark)
  | .inr b => if s = b then .inr (.inl ()) else .inr (.inr false)

omit [Fintype I] [Fintype P] in
theorem side_pin (s m : Bool) (t : Block I P) : side s (pin s m t) = t := by
  rcases t with i|b
  · rfl
  · cases s <;> cases b <;> rfl

theorem side_parity (s : Bool) (t : Bool → ZMod 2) :
    (∑ x : Sites I P, reserve t (side s x)) = t s := by
  simp [Fintype.sum_sum_type,side,reserve, show (2 : ZMod 2) = 0 by decide]

def standard (I P : Type) [Fintype I] [Fintype P] :
    Blocks I P (Sites I P) (Sites I P) where
  left := side false
  right := side true
  markL := pin false true
  markR := pin true true
  labL := side_pin false true
  labR := side_pin true true
  fixed x y := side false x = side true y ∧
    (x = pin false false (side false x) ∨ y = pin true false (side true y))
  within _ _ h := h.1
  missing _ := False
  unique _ _ h := h.elim
  keep _ := id
  soleL _ h := h.elim
  soleR _ h := h.elim
  stars t _ := by
    refine ⟨pin false false t,pin true false t,?_,?_,?_⟩
    · simp only [side_pin,or_self,and_self]
    · intro i hi
      simp only [side_pin,hi,or_true,and_self]
    · intro j hj
      simp only [side_pin,hj,true_or,and_self]
  parityL := side_parity false
  parityR := side_parity true

assert_kernel_only standard

end Blocks
end TetraStereo.Combinatorics.SpinReturn.Lattice

