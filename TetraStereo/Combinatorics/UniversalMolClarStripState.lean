import TetraStereo.Combinatorics.UniversalMolClarStripPhases

/-! # A sharp support theorem for a maximum fiber

The active union consists of one straight component per bit and
the remaining fixed dimers. The support contains every perfect
matching of this union. On each chain a local choice is indexed
by one of two end gaps or by an active internal bond, so the
support size is the product of two plus the active chord counts.
Moreover the actual coefficients factor into nonvanishing local
tables, normalized at the reference matching and genuinely
complex on every chain.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P : Perm I}
  {A : Finset (Perm I)} {c : Perm I → ℂ} {n : ℕ} {U : Fin n → Finset (Sites I)}
  {a : Chart E} {B : Finset Point} {S : Fin n → Finset (Face B)}
  {f : Poly (Sites I)} {x : Bits I}

structure Extremal (a : Chart E) (A : Finset (Perm I)) (c : Perm I → ℂ)
    (P : Perm I) (U : Fin n → Finset (Sites I)) (S : Fin n → Finset (Face B)) : Prop where
  graph : Active a A P U S
  full : ∀ T, T ∈ A ↔ ∀ r, ∃ V ∈ A, V r = T r
  independent : Function.Bijective (projection a A S)
  size : A.card = ∏ i, (2 + (internalBonds a A (S i)).card)
  factors : ∃ R : RatioTable a A S,
    (∀ i z, R i z ≠ 0) ∧
    (∀ i, R i (projection a A S ⟨P,graph.base⟩ i) = 1) ∧
    (∀ i, ∃ z, conj (R i z) ≠ R i z) ∧
    ∀ T (t : T ∈ A), c T = c P * ∏ i, R i (projection a A S ⟨T,t⟩ i)

theorem Extremal.lower (h : Extremal a A c P U S) : 2 ^ n ≤ A.card := by
  rw [h.size]
  have b : ∏ _i : Fin n, (2 : ℕ) = 2 ^ n := by simp
  rw [← b]
  exact prod_le_prod' fun _ _ => Nat.le_add_right ..

theorem Extremal.minimal (h : Extremal a A c P U S) :
    A.card = 2 ^ n ↔ ∀ i, internalBonds a A (S i) = ∅ := by
  constructor
  · intro eq i
    by_contra k
    have v : 0 < (internalBonds a A (S i)).card := card_pos.mpr (nonempty_iff_ne_empty.mpr k)
    have r : (∏ _i : Fin n, (2 : ℕ)) < ∏ j, (2 + (internalBonds a A (S j)).card) :=
      prod_lt_prod (fun _ _ => by decide) (fun _ _ => Nat.le_add_right ..)
        ⟨i,mem_univ _,by omega⟩
    rw [← h.size,eq] at r
    simp at r
  intro k
  rw [h.size];simp [k]

theorem Active.phase (D : Active a A P U S) {i} (h : Phase A c P (U i)) :
    Phase A c P (sites a (S i)) := by
  obtain ⟨T,t,away,k⟩ := h
  refine ⟨T,t,?_,k⟩
  intro r m
  by_cases u : Sum.inr r ∈ U i
  · exact by_contra fun n => m ((D.right _ _).mpr ⟨u,T,t,n⟩)
  exact away _ u

theorem state (G : Solid a B) (cl : ClarNumber E n) (e : Expansion E f) (t : Thin f)
    (h : Split (pt x) f n) :
    ∃ (P : Perm I) (U : Fin n → Finset (Sites I)) (S : Fin n → Finset (Face B)),
      Extremal a e.s e.a P U S := by
  obtain ⟨P,U,cuts,localCuts⟩ := split_phases a e t h
  obtain ⟨S,D⟩ := cuts.active G cl
  have box (i) := (localCuts i).1
  obtain ⟨R,nz,unit,change,prod⟩ := D.ratios box e.active
  refine ⟨P,U,S,D,D.full box G e.ok,D.bijective box,D.product box G e.ok,
    R,nz,unit,?_,prod⟩
  intro i
  obtain ⟨T,m,off,k⟩ := D.phase (localCuts i).2
  exact ⟨projection a e.s S ⟨T,m⟩ i,by rw [change T m i off];exact k⟩

/-- Any collection of the maximum size in the normalized ambient fiber suffices.
Only the reference polynomial needs an expansion hypothesis. -/
theorem attained (G : Solid a B) (cl : ClarNumber E n) (e : Expansion E f) (t : Thin f)
    (b : Based (pt x) f) (s : Finset (Poly (Sites I))) (k : s.card = 2 ^ n)
    (fiber : ∀ g ∈ s, Based (pt x) g ∧ Thin g ∧ Same g f) :
    ∃ (P : Perm I) (U : Fin n → Finset (Sites I)) (S : Fin n → Finset (Face B)),
      Extremal a e.s e.a P U S := by
  obtain ⟨l,h⟩ := split_exists b
  obtain ⟨y,hy,hy'⟩ := xz_fiber (point_grid x) t h
  have sub : s ⊆ y := fun g m => (hy' g).mpr (fiber g m)
  have lo := card_le_card sub
  rw [k,hy,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at lo
  obtain ⟨P,m,_⟩ := e.compatible x (by rw [show MvPolynomial.eval (pt x) f = 1 from b];exact one_ne_zero)
  obtain ⟨_,r,upper,_⟩ := minimax G (e.ok _ m)
  have eq := Nat.le_antisymm ((upper l (e.packing a t h)).trans (cl.2 _ r.1)) lo
  exact state G cl e t (eq ▸ h : Split (pt x) f n)

assert_kernel_only state
assert_kernel_only attained
assert_kernel_only Extremal.minimal
end
end TetraStereo.Clar.Hex.Strip
