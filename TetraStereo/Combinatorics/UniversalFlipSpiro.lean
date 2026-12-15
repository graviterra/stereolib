import TetraStereo.Combinatorics.UniversalFlipCycleAll

/-!
# Motion factors exactly at a single shared label

A relation on the new labels must allow arbitrary simultaneous
translations. The old relation need only depend on its own labels.
Neither relation needs to be connected. The two paths run at the same
time, translating the new piece to track the common site. In the
disjoint case any new label can serve as the anchor.

In particular any number of positive-edge polygons can be attached,
in any order admitting this construction. Nonadjacent collisions and
segment crossings are allowed. A condition involving sites in different
pieces cannot be silently added to the intersection.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open Set HexagonStrip
open scoped unitInterval

variable {A J : Type}

def Supported (used : Set A) (R : Set (A → V)) : Prop :=
  ∀ p ∈ R, ∀ q, (∀ i ∈ used, q i = p i) → q ∈ R

def Translates (S : Set (J → V)) : Prop :=
  ∀ p ∈ S, ∀ u : V, (fun i => u + p i) ∈ S

def attach (R : Set (A → V)) (e : J ↪ A) (S : Set (J → V)) : Set (A → V) :=
  {p | p ∈ R ∧ p ∘ e ∈ S}

variable {used : Set A} {R : Set (A → V)} {S : Set (J → V)} {p q : A → V}

theorem Supported.attach (old : Supported used R) (e : J ↪ A) (S : Set (J → V)) :
    Supported (used ∪ range e) (Cone.attach R e S) := by
  rintro x ⟨hx,hxs⟩ y eq
  have agree : y ∘ e = x ∘ e := funext fun i => eq _ (Or.inr ⟨i,rfl⟩)
  exact ⟨old x hx y (fun i hi => eq i (Or.inl hi)),agree.symm ▸ hxs⟩

theorem Translates.attach (old : Translates R) (e : J ↪ A) (piece : Translates S) :
    Translates (Cone.attach R e S) := fun x h u =>
  ⟨old x h.1 u,piece _ h.2 u⟩

/-- Exact factorization at an articulation. A disjoint attachment is
included by taking an arbitrary anchor. -/
theorem joined_attach_iff (old : Supported used R) (e : J ↪ A) (a : J)
    (fresh : ∀ i, e i ∈ used → i = a) (shift : Translates S) :
    JoinedIn (attach R e S) p q ↔ JoinedIn R p q ∧ JoinedIn S (p ∘ e) (q ∘ e) := by
  constructor
  · intro path
    have read : Continuous (fun x : A → V => x ∘ e) := continuous_pi fun i =>
      continuous_apply (e i)
    refine ⟨path.mono (fun _ h => h.1),(path.map read).mono ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  rintro ⟨⟨γ,hγ⟩,⟨δ,hδ⟩⟩
  let u (t : I) := γ t (e a) - δ t a
  let f (t : I) := Function.extend e (fun i => u t + δ t i) (γ t)
  have localEq (t : I) (i : J) : f t (e i) = u t + δ t i :=
    e.injective.extend_apply _ _ _
  have outside (i : A) (h : ¬ ∃ j, e j = i) (t : I) : f t i = γ t i :=
    Function.extend_apply' _ _ _ h
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      simp only [localEq,u]
      have c : Continuous (fun t => γ t (e a)) := (continuous_apply (e a)).comp γ.continuous
      have d (l : J) : Continuous (fun t => δ t l) := (continuous_apply l).comp δ.continuous
      exact (c.sub (d a)).add (d j)
    simp only [outside i h]
    exact (continuous_apply i).comp γ.continuous
  have src : f 0 = p := by
    funext i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      simp [localEq,u]
    rw [outside i h,γ.source]
  have dst : f 1 = q := by
    funext i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      simp [localEq,u]
    rw [outside i h,γ.target]
  refine ⟨⟨⟨f,cf⟩,src,dst⟩,fun t => ?_⟩
  change f t ∈ R ∧ f t ∘ e ∈ S
  have read : f t ∘ e = fun i => u t + δ t i := funext (localEq t)
  rw [read]
  refine ⟨old _ (hγ t) _ ?_,shift _ (hδ t) _⟩
  intro i hi
  by_cases h : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := h
    rw [fresh j hi,localEq]
    exact sub_add_cancel _ _
  exact outside i h t

/-- A piece may be empty. Endpoint membership is the only remaining
condition for the existence of a path in a piece. -/
structure Piece (used : Set A) (R : Set (A → V)) : Prop where
  supported : Supported used R
  shifts : Translates R
  join : ∀ p ∈ R, ∀ q ∈ R, JoinedIn R p q

theorem Piece.free : Piece (∅ : Set A) univ := by
  refine ⟨fun _ _ _ _ => trivial,fun _ _ _ => trivial,?_⟩
  intro x _ y _
  exact joinedIn_univ.mpr (PathConnectedSpace.joined x y)

theorem Piece.graft (old : Piece used R) (e : J ↪ A) (a : J)
    (fresh : ∀ i, e i ∈ used → i = a) (piece : Piece univ S) :
    Piece (used ∪ range e) (attach R e S) := by
  refine ⟨old.supported.attach e S,old.shifts.attach e piece.shifts,?_⟩
  rintro x ⟨hx,hxs⟩ y ⟨hy,hys⟩
  exact (joined_attach_iff old.supported e a fresh piece.shifts).mpr
    ⟨old.join _ hx _ hy,piece.join _ hxs _ hys⟩

theorem polygon_piece {n : ℕ} {l h : Fin (n+3) → ℝ} (hl : ∀ i, 0 < l i) :
    Piece univ (polygon l h) := by
  constructor
  · intro x hx y eq
    exact (show x = y from funext fun i => (eq i trivial).symm) ▸ hx
  · intro x hx u i
    simp only [add_sub_add_left_eq_sub]
    exact hx i
  exact fun _ hx _ hy => (positive_cycle hl).mpr ⟨hx,hy⟩

/-- A certificate for a family of labelled positive-edge cycles.
Each successive polygon meets the previous union at most at its
designated vertex. Lower and upper bounds are in squared lengths. -/
inductive Spiro : Set A → Set (A → V) → Prop
  | free : Spiro ∅ univ
  | graft {used : Set A} {R : Set (A → V)} {n : ℕ} {l h : Fin (n+3) → ℝ}
      (old : Spiro used R) (e : Fin (n+3) ↪ A) (a : Fin (n+3))
      (fresh : ∀ i, e i ∈ used → i = a) (hl : ∀ i, 0 < l i) :
      Spiro (used ∪ range e) (attach R e (polygon l h))

theorem Spiro.piece (cert : Spiro used R) : Piece used R := by
  induction cert with
  | free => exact Piece.free
  | graft old e a fresh hl ih => exact ih.graft e a fresh (polygon_piece hl)

theorem Spiro.joined_iff (cert : Spiro used R) :
    JoinedIn R p q ↔ p ∈ R ∧ q ∈ R :=
  ⟨fun h => h.mem,fun h => cert.piece.join _ h.1 _ h.2⟩

assert_kernel_only joined_attach_iff
assert_kernel_only Piece.graft
assert_kernel_only polygon_piece
assert_kernel_only Spiro.joined_iff

end TetraStereo.Combinatorics.Universal.Flip.Cone
