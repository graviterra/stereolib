import TetraStereo.Combinatorics.UniversalPlaneData

/-!
# Coherent transport between sign words

The pairwise rule is a hypothesis about the accepted masks. For each
lift bit there is a block of k sites carrying its relative change.
The m remaining sites are free unless the entire change is constant,
when the same change is required everywhere. These are abstract site
labels. This file does not establish that a geometric cost has this rule.

For all pairs at once, composition is equivalent to computing the
difference of two anchored frame assignments. Complementary words
then have opposite values at each free site.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Transport

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Site (n k m : ℕ) := (Fin n × Fin k) ⊕ Fin m
abbrev Mask (n k m : ℕ) := Site n k m → Bool
abbrev Frame (n k m : ℕ) := Word n → Mask n k m
abbrev Family (n k m : ℕ) := Word n → Word n → Mask n k m

variable {n k m : ℕ}

def origin : Word n := fun _ => false
def flip (w : Word n) : Word n := fun i => !(w i)

def Rule (w v : Word n) (masks : Mask n k m) :=
  (∀ i j, masks (.inl (i,j)) = (w i ^^ v i)) ∧
  ∀ c : Bool, (∀ i, (w i ^^ v i) = c) → ∀ s, masks s = c

def Coherent (p : Family n k m) :=
  ∀ w v z s, (p w v s ^^ p v z s) = p w z s

def Valid (p : Family n k m) := Coherent p ∧ ∀ w v, Rule w v (p w v)

def Anchored (g : Frame n k m) :=
  (∀ s, g origin s = false) ∧
  (∀ w i j, g w (.inl (i,j)) = w i) ∧
  ∀ w t, g (flip w) (.inr t) = !(g w (.inr t))

def transport (g : Frame n k m) : Family n k m := fun w v s => g w s ^^ g v s

abbrev Systems (n k m : ℕ) := {p : Family n k m // Valid p}
abbrev Frames (n k m : ℕ) := {g : Frame n k m // Anchored g}

variable {p : Family n k m} {g : Frame n k m}

@[simp] theorem flip_flip (w : Word n) : flip (flip w) = w := by
  funext i
  simp [flip]

theorem coherent_transport (g : Frame n k m) : Coherent (transport g) := by
  intro w v z s
  simp only [transport]
  cases g w s <;> cases g v s <;> cases g z s <;> rfl

theorem Anchored.opposite (h : Anchored g) (w : Word n) (s : Site n k m) :
    g (flip w) s = !(g w s) := by
  rcases s with ⟨i,j⟩|t
  · simp only [h.2.1,flip]
  exact h.2.2 w t

theorem Anchored.valid (h : Anchored g) : Valid (transport g) := by
  refine ⟨coherent_transport g,fun w v => ⟨fun i j => ?_,?_⟩⟩
  · simp only [transport,h.2.1]
  intro c constant s
  cases c
  · have same : w = v := by
      funext i
      have eq := constant i
      cases e : w i <;> cases f : v i <;> simp_all only [Bool.false_xor,Bool.true_xor,
        Bool.not_false,Bool.not_true,Bool.true_eq_false]
    simp [transport,same]
  have same : v = flip w := by
    funext i
    have eq := constant i
    simp only [flip]
    cases e : w i <;> cases f : v i <;> simp_all
  rw [transport,same,h.opposite]
  cases g w s <;> rfl

theorem Valid.anchor (h : Valid p) : Anchored (p origin) := by
  refine ⟨(h.2 origin origin).2 false (fun _ => rfl),?_,?_⟩
  · intro w i j
    simpa only [origin,Bool.false_xor] using (h.2 origin w).1 i j
  intro w t
  have change : p w (flip w) (.inr t) = true := by
    apply (h.2 w (flip w)).2
    intro i
    unfold flip
    cases w i <;> rfl
  have move := h.1 origin w (flip w) (.inr t)
  rw [change] at move
  exact move.symm.trans (by cases p origin w (.inr t) <;> rfl)

theorem Coherent.recover (h : Coherent p) : transport (p origin) = p := by
  funext w v s
  have rel := h origin w v s
  rw [transport,← rel]
  cases p origin w s <;> cases p w v s <;> rfl

theorem Anchored.recover (h : Anchored g) : transport g origin = g := by
  funext v s
  simp [transport,h.1]

def frameEquiv (n k m : ℕ) : Systems n k m ≃ Frames n k m where
  toFun p := ⟨p.val origin,p.property.anchor⟩
  invFun g := ⟨transport g.val,g.property.valid⟩
  left_inv p := Subtype.ext p.property.1.recover
  right_inv g := Subtype.ext g.property.recover

theorem valid_iff : Valid p ↔ ∃! g, Anchored g ∧ p = transport g := by
  constructor
  · intro h
    refine ⟨p origin,⟨h.anchor,h.1.recover.symm⟩,?_⟩
    rintro g ⟨ok,eq⟩
    rw [eq,ok.recover]
  rintro ⟨g,⟨ok,rfl⟩,_⟩
  exact ok.valid

/-- Substitute any local optimality predicate once its exact pairwise
classification has been proved. -/
theorem optimal_iff (optimal : Word n → Word n → Mask n k m → Prop)
    (rule : ∀ w v a, optimal w v a ↔ Rule w v a) :
    Coherent p ∧ (∀ w v, optimal w v (p w v)) ↔
      ∃! g, Anchored g ∧ p = transport g := by
  simp only [rule]
  exact valid_iff

assert_kernel_only coherent_transport
assert_kernel_only Anchored.opposite
assert_kernel_only Anchored.valid
assert_kernel_only Valid.anchor
assert_kernel_only Coherent.recover
assert_kernel_only Anchored.recover
assert_kernel_only frameEquiv
assert_kernel_only valid_iff
assert_kernel_only optimal_iff
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Transport
