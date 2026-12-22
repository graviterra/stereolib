import TetraStereo.Gaussian.HatArithmeticUnrestricted

/-!
# Graviterra — realization and uniqueness of every finite cut list

Every weak height cut at a value in [0,1] and every strict height cut
at a value in (0,1] can occur independently in a diagonal form. Two
forms describe naturally equivalent predicates exactly when the cuts,
including their boundary conventions, agree up to permutation.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I] {C D : I → Set ℝ}

local instance (priority := high) scalarModuleLists : Module (Center S) (Space S) := action S

lemma IsThreshold.lower {A : Set ℝ} (h : IsThreshold A) {x y} (hy : y ∈ A) (hx : x ≤ y) :
    x ∈ A := by
  rcases h with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩
  · exact hx.trans hy
  exact hx.trans_lt hy

lemma IsThreshold.zero {A : Set ℝ} (h : IsThreshold A) : (0:ℝ) ∈ A := by
  rcases h with ⟨_,h,_,rfl⟩|⟨_,h,_,rfl⟩ <;> exact h

lemma IsThreshold.bound {A : Set ℝ} (h : IsThreshold A) {x} (hx : x ∈ A) : x ≤ 1 := by
  rcases h with ⟨r,_,h,rfl⟩|⟨r,_,h,rfl⟩
  · exact (show x ≤ r from hx).trans h
  exact (show x < r from hx).le.trans h

lemma IsThreshold.contains_max {A : Set ℝ} (_h : IsThreshold A) {x y} (hx : x ∈ A) (hy : y ∈ A) :
    max x y ∈ A := by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  rwa [max_eq_left e]

include d hn

lemma height_neg (x : Space S) : height (-x) ≤ height x := by
  have h := height_sub d hn 0 x
  rwa [zero_sub,zero_height d hn,max_eq_right (heights d hn x).1] at h

lemma height_add (x y : Space S) : height (x+y) ≤ max (height x) (height y) := by
  have h := height_sub d hn x (-y)
  rw [sub_neg_eq_add] at h
  exact h.trans (max_le_max le_rfl (height_neg d hn y))

def diagonalGroup (hc : ∀ i, IsThreshold (C i)) : AddSubgroup (I → Space S) where
  carrier := {x | ∀ i, height (x i) ∈ C i}
  zero_mem' i := (hc i).lower (hc i).zero (zero_height d hn).le
  add_mem' {x y} hx hy i :=
    (hc i).lower ((hc i).contains_max (hx i) (hy i)) (height_add d hn (x i) (y i))
  neg_mem' {x} hx i := (hc i).lower (hx i) (height_neg d hn (x i))

omit [Fintype I] in
lemma factors (hc : ∀ i, IsThreshold (C i)) (i : I) :
    Part (Center S) {x : Space S | height x ∈ C i} := by
  refine ⟨(hc i).lower (hc i).zero (zero_height d hn).le,?_⟩
  intro T x hx
  exact (hc i).lower hx ((reachable d hn x (T x)).mp ⟨T,rfl⟩)

lemma cut_ext {A B : Set ℝ} (ha : IsThreshold A) (hb : IsThreshold B)
    (he : {x : Space S | height x ∈ A} = {x : Space S | height x ∈ B}) : A = B := by
  ext r
  rcases lt_or_ge r 0 with h|h
  · exact iff_of_true (ha.lower ha.zero h.le) (hb.lower hb.zero h.le)
  rcases le_or_gt r 1 with k|k
  · obtain ⟨x,hx,_⟩ := realize_height d hn h k
    rw [← hx]
    exact Set.ext_iff.mp he (x ())
  exact iff_of_false (fun e => k.not_ge (ha.bound e)) (fun e => k.not_ge (hb.bound e))

variable [IsLocalRing (Center S)]

theorem realize_cuts (hc : ∀ i, IsThreshold (C i)) :
    ∃ P : AddSubgroup (I → Space S), Reflective P ∧ Realizes P C := by
  let P := diagonalGroup d hn hc
  refine ⟨P,fun T _ x hx i => (factors d hn hc i).2 T _ (hx i),
    LinearEquiv.refl (Center S) _,fun _ _ => rfl,fun _ => Iff.rfl,fun x => ?_⟩
  exact score_rectangle (IsLocalRing.residue (Center S)) IsLocalRing.residue_surjective
    (fun _ => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp)
    (fun i => {z : Space S | height z ∈ C i}) x (factors d hn hc)

theorem list_iff {P Q : AddSubgroup (I → Space S)} (hp : Reflective P) (hq : Reflective Q)
    (hc : ∀ i, IsThreshold (C i)) (hd : ∀ i, IsThreshold (D i))
    (pc : Realizes P C) (qd : Realizes Q D) :
    Equivalent (P : Set (I → Space S)) (Q : Set (I → Space S)) ↔
      ∃ e : I ≃ I, ∀ i, D (e i) = C i := by
  obtain ⟨_,_,_,p⟩ := pc
  obtain ⟨_,_,_,q⟩ := qd
  rw [unrestricted_iff d hn P Q hp hq]
  constructor
  · intro h
    let K := fun i => {x : Space S | height x ∈ C i}
    let L := fun i => {x : Space S | height x ∈ D i}
    have h' (j) : Part (Center S) (Sum.elim K L j) := by
      cases j with
      | inl i => exact factors d hn hc i
      | inr i => exact factors d hn hd i
    obtain ⟨e,he⟩ := Chain.recover K L
      (fun i j => parts_chain (splitting d hn) (h' i) (h' j)) (fun i => ⟨0,(h' i).1⟩)
      (fun x => (p x).symm.trans ((h x).trans (q x)))
    exact ⟨e,fun i => cut_ext d hn (hd _) (hc _) (he i)⟩
  rintro ⟨e,he⟩ x
  rw [p,q]
  exact Nat.card_congr (Equiv.subtypeEquiv e fun i => by rw [he])

#print axioms diagonalGroup
#print axioms cut_ext
#print axioms realize_cuts
#print axioms list_iff

end Graviterra.Hat.Arithmetic.Vectors
