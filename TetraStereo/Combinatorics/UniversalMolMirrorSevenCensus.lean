import TetraStereo.Combinatorics.UniversalMolMirrorTheta
import TetraStereo.Combinatorics.UniversalMolMirrorCenteredCollapse

/-!
# Two seven-sheet covers with identical spatial pair observations

Co-locate the seven sheets over each role. A permutation on *ordered
pairs* preserves roles, adjacency, diagonal entries and reversal. It can
choose the sheet over the right endpoint separately for each gate.
An atom permutation would have to make one choice work at every gate.
The observations here permit multiple labels at the same coordinates.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open HexagonStrip MolIdeal

/-- One shared coding of both endpoint roles and the adjacency bit. -/
noncomputable def paint (dual : Bool) : Deck.Paint Vertex := fun x y =>
  (((Fintype.equivFin (Role × Role × Bool)) (x.1,y.1,decide (adj dual x y))).val : ℝ)

theorem paint_eq (x y u v : Vertex) :
    paint false x y = paint true u v ↔
      x.1 = u.1 ∧ y.1 = v.1 ∧ (adj false x y ↔ adj true u v) := by
  simp only [paint, Nat.cast_inj, Fin.val_inj, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, decide_eq_decide]

private def change : Role → Role → Equiv.Perm Sheet
  | .right, .via g => (route false g).symm.trans (route true g)
  | _, _ => Equiv.refl _

/-- Only a right endpoint opposite a gate is reindexed. -/
def reorder : Equiv.Perm (Vertex × Vertex) where
  toFun e := ((e.1.1, change e.1.1 e.2.1 e.1.2), (e.2.1, change e.2.1 e.1.1 e.2.2))
  invFun e := ((e.1.1, (change e.1.1 e.2.1).symm e.1.2),
    (e.2.1, (change e.2.1 e.1.1).symm e.2.2))
  left_inv := by rintro ⟨⟨r,i⟩,s,j⟩; simp
  right_inv := by rintro ⟨⟨r,i⟩,s,j⟩; simp

theorem reorder_swap (x y : Vertex) :
    reorder (y,x) = (reorder (x,y)).swap := rfl

theorem reorder_diagonal (x : Vertex) : reorder (x,x) = (x,x) := by
  rcases x with ⟨r,i⟩
  cases r <;> rfl

theorem reorder_equal (x y : Vertex) :
    (reorder (x,y)).1 = (reorder (x,y)).2 ↔ x = y := by
  constructor
  · intro h
    have sw : reorder (x,y) = reorder (y,x) := by
      rw [reorder_swap x y]
      exact Prod.ext h h.symm
    exact congrArg Prod.fst (reorder.injective sw)
  · rintro rfl
    rw [reorder_diagonal]

theorem reorder_edges (x y : Vertex) :
    adj false x y ↔ adj true (reorder (x,y)).1 (reorder (x,y)).2 := by
  rcases x with ⟨r,i⟩
  rcases y with ⟨s,j⟩
  cases r <;> cases s <;>
    simp [reorder, change, adj, Equiv.symm_apply_eq]

theorem reorder_paint (x y : Vertex) :
    paint false x y = paint true (reorder (x,y)).1 (reorder (x,y)).2 :=
  (paint_eq ..).mpr ⟨rfl, rfl, reorder_edges x y⟩

/-- Every additive test of ordered-pair data, even one including
a separate diagonal flag, agrees on the co-located observations. -/
theorem every_pair_sum (p : Role → V) (test : V → V → ℝ → Bool → ℝ) :
    (∑ e : Vertex × Vertex,
      test (p e.1.1) (p e.2.1) (paint false e.1 e.2) (decide (e.1 = e.2))) =
    (∑ e : Vertex × Vertex,
      test (p e.1.1) (p e.2.1) (paint true e.1 e.2) (decide (e.1 = e.2))) := by
  rw [← Equiv.sum_comp reorder (fun e => test (p e.1.1) (p e.2.1)
    (paint true e.1 e.2) (decide (e.1 = e.2)))]
  refine Finset.sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  rw [reorder_paint, decide_eq_decide.mpr (reorder_equal x y)]
  rfl

theorem centered_equal (p : Role → V) :
    Centered.signature false (paint false) (p ∘ Prod.fst) =
    Centered.signature false (paint true) (p ∘ Prod.fst) := by
  apply Centered.direct_census_iff.mpr
  exact ⟨Michel.reflection, Michel.reflection_improper, reorder,
    fun x y => ⟨rfl, rfl, reorder_paint x y⟩⟩

theorem deck_equal (p : Role → V) :
    Deck.signature false (paint false) (p ∘ Prod.fst) =
    Deck.signature false (paint true) (p ∘ Prod.fst) :=
  (Centered.deck_iff false).mp (centered_equal p)

theorem paint_induces (σ : Equiv.Perm Vertex)
    (h : ∀ i j, paint false i j = paint true (σ i) (σ j)) :
    ∃ u : Equiv.Perm Sheet, ∀ g i, u (route false g i) = route true g (u i) := by
  have e (i j) := (paint_eq ..).mp (h i j)
  exact induces σ (fun i => (e i i).1.symm) (fun i j => (e i j).2.2.mp)

theorem direct_induces {p q : Vertex → V} (h : Deck.direct (paint false) (paint true) p q) :
    ∃ u : Equiv.Perm Sheet, ∀ g i, u (route false g i) = route true g (u i) := by
  obtain ⟨σ,l,_⟩ := h
  exact paint_induces σ l

theorem paired_induces {p q : Vertex → V} (h : Deck.paired (paint false) (paint true) p q) :
    ∃ u : Equiv.Perm Sheet, ∀ g i, u (route false g i) = route true g (u i) := by
  obtain ⟨σ,l,_⟩ := h
  exact paint_induces σ l

assert_kernel_only paint_eq
assert_kernel_only reorder_swap
assert_kernel_only reorder_diagonal
assert_kernel_only reorder_equal
assert_kernel_only reorder_edges
assert_kernel_only reorder_paint
assert_kernel_only every_pair_sum
assert_kernel_only centered_equal
assert_kernel_only deck_equal
assert_kernel_only paint_induces
assert_kernel_only direct_induces
assert_kernel_only paired_induces
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
