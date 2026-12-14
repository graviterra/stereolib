import TetraStereo.Combinatorics.ContactSixRows
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.EquivFin

/-! # Independent pair substitutions in a failing sextet

An ordered edge is a pair of normalized sign solutions. Equal binary
differences imply congruent indicator sums modulo twice the generated
lattice. Thus the obstruction survives three independent substitutions,
including ones which change all six rows. Every cell defined by the
three differences must display all four relative sign patterns.
-/

namespace TetraStereo.Combinatorics.ContactSextetMatch

open TetraStereo.Combinatorics.ContactFourPoint (normalized indicator generated)
open TetraStereo.Combinatorics.ContactSixRows (evenBits covers)

variable {I : Type*} {V : Submodule ℝ (I → ℝ)} {p : I}

abbrev Edge (V : Submodule ℝ (I → ℝ)) (p : I) := ↥(normalized V p) × ↥(normalized V p)

def delta (e : Edge V p) (i : I) : Bool := e.1.val i ^^ e.2.val i

def relative (e g : Edge V p) (i : I) : Bool := e.1.val i ^^ g.1.val i

def row (x : ↥(normalized V p)) : generated V p :=
  ⟨indicator x.val, Submodule.subset_span ⟨_, x.property, rfl⟩⟩

def mass (e : Edge V p) : generated V p := row e.1 + row e.2

def packet (e f g : Edge V p) : generated V p := mass e + mass f + mass g

variable {e f g e' f' g' : Edge V p}

/-- Congruence is in the generated lattice itself, before saturation. -/
theorem exchange (h : delta e = delta e') :
    ∃ z : generated V p, mass e = mass e' + (z + z) := by
  have four : ContactFourPoint.four e.1.val e.2.val e'.1.val e'.2.val := by
    intro i
    have hi := congrFun h i
    unfold delta at hi
    rw [hi]
    cases e'.1.val i <;> cases e'.2.val i <;> decide
  obtain ⟨u, hu, eq⟩ := ContactFourPoint.generated_half e.1.property e.2.property
    e'.1.property e'.2.property four
  let w : generated V p := ⟨u, hu⟩
  have pair : mass e + mass e' = w + w := by
    apply Subtype.ext
    rw [two_smul, add_assoc (indicator e.1.val + indicator e.2.val)] at eq
    exact eq
  refine ⟨w - mass e', ?_⟩
  rw [← add_sub_add_comm, ← pair]
  abel

/-- Every additive parity test on the indicator lattice gives a Freiman bit. -/
theorem freiman (χ : generated V p →+ ZMod 2) (h : delta e = delta e') :
    χ (row e.1) + χ (row e.2) = χ (row e'.1) + χ (row e'.2) := by
  obtain ⟨z, hz⟩ := exchange h
  have eq : χ (mass e) = χ (mass e') := by
    rw [hz, map_add, map_add, show χ z + χ z = 0 from
      (show ∀ a : ZMod 2, a + a = 0 by decide) _, add_zero]
  simpa only [mass, map_add] using eq

/-- The parity test detecting failure need not be specified. -/
structure Failing (e f g : Edge V p) : Prop where
  parity : ∀ i, (delta e i ^^ delta f i) = delta g i
  obstruction : ¬ Even (packet e f g)

theorem from_character (χ : generated V p →+ ZMod 2)
    (parity : ∀ i, (delta e i ^^ delta f i) = delta g i)
    (odd : χ (mass e) + χ (mass f) + χ (mass g) = 1) : Failing e f g := by
  refine ⟨parity, ?_⟩
  rintro ⟨z, hz⟩
  have eq : χ (packet e f g) = 1 := by simpa [packet] using odd
  rw [hz, map_add, show χ z + χ z = 0 from
    (show ∀ a : ZMod 2, a + a = 0 by decide) _] at eq
  exact zero_ne_one eq

theorem replace (bad : Failing e f g)
    (he : delta e = delta e') (hf : delta f = delta f') (hg : delta g = delta g') :
    Failing e' f' g' := by
  refine ⟨by simpa only [← he, ← hf, ← hg] using bad.parity, ?_⟩
  obtain ⟨u, hu⟩ := exchange he
  obtain ⟨v, hv⟩ := exchange hf
  obtain ⟨w, hw⟩ := exchange hg
  rintro ⟨q, hq⟩
  apply bad.obstruction
  refine ⟨q + u + v + w, ?_⟩
  unfold packet at hq ⊢
  rw [hu, hv, hw, show mass e' + (u + u) + (mass f' + (v + v)) + (mass g' + (w + w)) =
    mass e' + mass f' + mass g' + (u + u + (v + v) + (w + w)) by abel, hq]
  abel

def six (e f g : Edge V p) : Fin 6 → I → Bool :=
  ![e.1.val,e.2.val,f.1.val,f.2.val,g.1.val,g.2.val]

private theorem packet_sum (e f g : Edge V p) :
    (packet e f g).val = ∑ j, indicator (six e f g j) := by
  simp [packet, mass, row, Fin.sum_univ_succ, six, add_assoc]

private theorem parity_iff (e f g : Edge V p) (i : I) :
    (delta e i ^^ delta f i) = delta g i ↔ (packet e f g).val i % 2 = 0 := by
  have law : ∀ a b c d u v : Bool, ((a ^^ b) ^^ (c ^^ d)) = (u ^^ v) ↔
      ((a.toNat : ℤ) + b.toNat + (c.toNat + d.toNat) + (u.toNat + v.toNat)) % 2 = 0 := by
    decide
  exact law (e.1.val i) (e.2.val i) (f.1.val i) (f.2.val i) (g.1.val i) (g.2.val i)

/-- Pair up the six rows in any order before applying substitutions. -/
theorem repartition (bad : Failing e f g) (σ : Equiv.Perm (Fin 6))
    (perm : ∀ j, six e f g j = six e' f' g' (σ j)) : Failing e' f' g' := by
  have eq : packet e f g = packet e' f' g' := by
    apply Subtype.ext
    rw [packet_sum, packet_sum]
    exact Fintype.sum_equiv σ _ _ fun j => congrArg indicator (perm j)
  constructor
  · intro i
    rw [parity_iff, ← eq, ← parity_iff]
    exact bad.parity i
  · rw [← eq]
    exact bad.obstruction

theorem patterns (bad : Failing e f g) (v : Fin 6 → Bool) (hv : evenBits v = true) :
    ∃ i : I, ∃ b : Bool, ∀ j, six e f g j i = (b ^^ v j) := by
  apply covers (V := V) (p := p) _ _ _ v hv
  · intro j
    fin_cases j
    · exact e.1.property
    · exact e.2.property
    · exact f.1.property
    · exact f.2.property
    · exact g.1.property
    · exact g.2.property
  · intro i
    have law : ∀ a b c d u v : Bool, ((a ^^ b) ^^ (c ^^ d)) = (u ^^ v) →
        (!(a ^^ b ^^ c ^^ d ^^ u ^^ v)) = true := by decide
    exact law _ _ _ _ _ _ (bad.parity i)
  · rintro ⟨z, hz, eq⟩
    apply bad.obstruction
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    rw [packet_sum]
    rw [two_smul] at eq
    exact eq

/-- The third difference is forced by parity. -/
def cell (e f g : Edge V p) (u v : Bool) : Set I :=
  {i | delta e i = u ∧ delta f i = v ∧ delta g i = (u ^^ v)}

/-- After arbitrary independent substitutions, record the two relative
bits on the original cell, using the new third edge as reference. -/
def pairMap (e' f' g' : Edge V p) (C : Set I) (i : C) : Bool × Bool :=
  (relative e' g' i.val, relative f' g' i.val)

theorem full_cell (bad : Failing e f g)
    (he : delta e = delta e') (hf : delta f = delta f') (hg : delta g = delta g')
    (u v : Bool) : Function.Surjective (pairMap e' f' g' (cell e f g u v)) := by
  rintro ⟨a, b⟩
  let target : Fin 6 → Bool := ![a,a ^^ u,b,b ^^ v,false,u ^^ v]
  have ht : evenBits target = true := by
    cases a <;> cases b <;> cases u <;> cases v <;> decide
  obtain ⟨i, t, h⟩ := patterns (replace bad he hf hg) target ht
  have h0 : e'.1.val i = (t ^^ a) := h 0
  have h1 : e'.2.val i = (t ^^ (a ^^ u)) := h 1
  have h2 : f'.1.val i = (t ^^ b) := h 2
  have h3 : f'.2.val i = (t ^^ (b ^^ v)) := h 3
  have h4 : g'.1.val i = (t ^^ false) := h 4
  have h5 : g'.2.val i = (t ^^ (u ^^ v)) := h 5
  have inside : i ∈ cell e f g u v := by
    change delta e i = u ∧ delta f i = v ∧ delta g i = (u ^^ v)
    rw [he, hf, hg]
    simp only [delta, h0, h1, h2, h3, h4, h5]
    cases t <;> cases a <;> cases b <;> cases u <;> cases v <;> decide
  refine ⟨⟨i, inside⟩, ?_⟩
  simp only [pairMap, relative, h0, h2, h4]
  cases t <;> cases a <;> cases b <;> decide

/-- The two selected relative bits cannot agree up to a constant. -/
theorem distinct_splits (bad : Failing e f g)
    (he : delta e = delta e') (hf : delta f = delta f') (hg : delta g = delta g')
    (u v flip : Bool) :
    ¬ ∀ i ∈ cell e f g u v, relative e' g' i = (flip ^^ relative f' g' i) := by
  intro agree
  obtain ⟨i, hi⟩ := full_cell bad he hf hg u v (!flip, false)
  have eq := agree i.val i.property
  have first : relative e' g' i.val = !flip := congrArg Prod.fst hi
  have second : relative f' g' i.val = false := congrArg Prod.snd hi
  rw [first, second] at eq
  cases flip <;> contradiction

theorem four_per_cell (bad : Failing e f g) (u v : Bool) [Fintype (cell e f g u v)] :
    4 ≤ Fintype.card (cell e f g u v) := by
  simpa [Fintype.card_prod] using
    Fintype.card_le_of_surjective _ (full_cell bad rfl rfl rfl u v)

/-- A cell of minimum size realizes each pattern exactly once for
every choice of the three pairs. -/
theorem tight_cell (bad : Failing e f g)
    (he : delta e = delta e') (hf : delta f = delta f') (hg : delta g = delta g')
    (u v : Bool) [Fintype (cell e f g u v)] (size : Fintype.card (cell e f g u v) = 4) :
    Function.Bijective (pairMap e' f' g' (cell e f g u v)) := by
  exact (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨full_cell bad he hf hg u v, by simp [Fintype.card_prod, size]⟩

end TetraStereo.Combinatorics.ContactSextetMatch

assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.exchange
assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.freiman
assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.from_character
assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.replace
assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.repartition
assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.patterns
assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.full_cell
assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.distinct_splits
assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.four_per_cell
assert_kernel_only TetraStereo.Combinatorics.ContactSextetMatch.tight_cell
