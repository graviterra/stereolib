import TetraStereo.Combinatorics.ContactShadow

/-! # Pairing exposed arms with unconstrained partners

The predicate on old integer arms may, for example, test membership
of the real embedding in a linear subspace. The new arms do not enter
this predicate. The sign readings use products, whereas the integer
shadow uses addition after reduction modulo two.
-/

namespace TetraStereo.Combinatorics.ContactProjection

variable {I J K : Type*}

def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

def phase (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private theorem partner {s t : ℤ} (hs : Sign s) (b : ZMod 2) :
    Sign t ∧ s * t = phase b ↔ t = phase b * s := by
  rcases hs with rfl | rfl <;> unfold phase Sign <;> split <;> simp <;> omega

section Signs

variable (P : (K → ℤ) → Prop) (a b : I → K) (e : J → K)

/-- Old solutions with the prescribed readings on retained pairs. -/
def Signed (u : I → ZMod 2) (s : K → ℤ) : Prop :=
  P s ∧ (∀ k, Sign (s k)) ∧ ∀ i, s (a i) * s (b i) = phase (u i)

/-- The new partner signs occupy an independent copy of J. -/
def Extended (u : I → ZMod 2) (w : J → ZMod 2) (p : (K → ℤ) × (J → ℤ)) : Prop :=
  Signed P a b u p.1 ∧ ∀ j, Sign (p.2 j) ∧ p.1 (e j) * p.2 j = phase (w j)

variable (u : I → ZMod 2) (w : J → ZMod 2)

/-- In each fibre every old solution forces one new partner vector. -/
theorem extended_iff (s : K → ℤ) (t : J → ℤ) :
    Extended P a b e u w (s,t) ↔
      Signed P a b u s ∧ t = fun j => phase (w j) * s (e j) := by
  constructor
  · rintro ⟨hs,ht⟩
    exact ⟨hs,funext fun j => (partner (hs.2.1 (e j)) (w j)).mp (ht j)⟩
  · rintro ⟨hs,rfl⟩
    exact ⟨hs,fun j => (partner (hs.2.1 (e j)) (w j)).mpr rfl⟩

/-- Forgetting all new signs is inverse to completing the old assignment. -/
def complete : {s // Signed P a b u s} ≃ {p // Extended P a b e u w p} where
  toFun s := ⟨(s.val, fun j => phase (w j) * s.val (e j)),
    (extended_iff P a b e u w _ _).mpr ⟨s.property,rfl⟩⟩
  invFun p := ⟨p.val.1,p.property.1⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl
    ((extended_iff P a b e u w p.val.1 p.val.2).mp p.property).2.symm)

theorem signed_bijective : Function.Bijective (complete P a b e u w) :=
  (complete P a b e u w).bijective

theorem signed_projection :
    {x : (I → ZMod 2) × (J → ZMod 2) | ∃ p, Extended P a b e x.1 x.2 p} =
      {u | ∃ s, Signed P a b u s} ×ˢ Set.univ := by
  ext ⟨u,w⟩
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨⟨p.1,hp.1⟩,Set.mem_univ _⟩
  · rintro ⟨⟨s,hs⟩,_⟩
    exact ⟨_,(complete P a b e u w ⟨s,hs⟩).property⟩

end Signs

section Integers

variable (P : (K → ℤ) → Prop) (a b : I → K) (e : J → K)

def Reduced (u : I → ZMod 2) (s : K → ℤ) : Prop :=
  P s ∧ ∀ i, (s (a i) : ZMod 2) + s (b i) = u i

/-- All binary extensions occur even with the old integer witness fixed. -/
theorem free_residues (s : K → ℤ) (w : J → ZMod 2) :
    ∃ t : J → ℤ, ∀ j, (s (e j) : ZMod 2) + t j = w j := by
  have lift (j : J) := ZMod.intCast_surjective (w j - (s (e j) : ZMod 2))
  refine ⟨fun j => Classical.choose (lift j), fun j => ?_⟩
  rw [Classical.choose_spec (lift j), add_comm, sub_add_cancel]

theorem integer_projection :
    {x : (I → ZMod 2) × (J → ZMod 2) | ∃ s : K → ℤ, ∃ t : J → ℤ,
      Reduced P a b x.1 s ∧ ∀ j, (s (e j) : ZMod 2) + t j = x.2 j} =
      {u | ∃ s, Reduced P a b u s} ×ˢ Set.univ := by
  ext ⟨u,w⟩
  constructor
  · rintro ⟨s,t,hs,_⟩
    exact ⟨⟨s,hs⟩,Set.mem_univ _⟩
  · rintro ⟨⟨s,hs⟩,_⟩
    obtain ⟨t,ht⟩ := free_residues e s w
    exact ⟨s,t,hs,ht⟩

end Integers

open ContactShadow Module

/-- When the projected shadow of a block is full, restricting its
rational span costs at most one binary dimension per lost dimension. -/
theorem codimension [Fintype K] [Fintype I]
    (V W : Submodule ℚ (K → ℚ)) (P : (K → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2))
    (inc : W ≤ V) (full : (shadow V).map P = ⊤) :
    Fintype.card I - finrank (ZMod 2) ((shadow W).map P) ≤ finrank ℚ V - finrank ℚ W := by
  have h := directed V W P
  rw [full, loss, loss, inf_eq_right.mpr le_top, inf_eq_right.mpr inc,
    finrank_top, finrank_pi] at h
  exact h

assert_kernel_only TetraStereo.Combinatorics.ContactProjection.extended_iff
assert_kernel_only TetraStereo.Combinatorics.ContactProjection.signed_bijective
assert_kernel_only TetraStereo.Combinatorics.ContactProjection.signed_projection
assert_kernel_only TetraStereo.Combinatorics.ContactProjection.free_residues
assert_kernel_only TetraStereo.Combinatorics.ContactProjection.integer_projection
assert_kernel_only TetraStereo.Combinatorics.ContactProjection.codimension

end TetraStereo.Combinatorics.ContactProjection
