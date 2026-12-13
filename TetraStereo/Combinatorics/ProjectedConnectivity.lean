import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TetraStereo.Combinatorics.ProjectedTurns
import TetraStereo.Combinatorics.TwoColourSeparation

/-! # Recovering projected depths in every direction

For a finite placement X, measure the absolute depth difference on each
edge of a connected graph. The viewing covector v is arbitrary and
nonzero. We allow any rival assignment of scalar depths, up to a common
translation or a reflection followed by translation.

For each two-colouring, the sum of the two component-constant spaces
has dimension r + b − 1. We impose transversality to these spaces when
both colours are disconnected and the codimension is at least d.
Conversely, to expose a small separator, ordinary affine general position
is sufficient. One placement can satisfy both conditions for all graphs
on the same vertex set. The final existence theorem constructs this
choice by avoiding finitely many proper subspaces.
-/

namespace TetraStereo.Combinatorics.ProjectedConnectivity

open Finset ProjectedTurns TwoColourSeparation

noncomputable section

variable {V : Type*} {d : ℕ} {X : V → Fin d → ℝ} {adj : V → V → Prop}
  {colour : V → V → Bool} {z w : V → ℝ}

def depth (X : V → Fin d → ℝ) (v : Fin d → ℝ) (i : V) : ℝ :=
  ∑ k, v k * X i k

def SameDifferences (adj : V → V → Prop) (z w : V → ℝ) : Prop :=
  ∀ i j, adj i j → |delta w i j| = |delta z i j|

def AllViews (adj : V → V → Prop) (X : V → Fin d → ℝ) : Prop :=
  ∀ v, v ≠ 0 → ∀ w, SameDifferences adj (depth X v) w → ¬ Nontrivial (depth X v) w

/-- No affine hyperplane contains more than d of the labelled points. -/
def AffineGeneral (X : V → Fin d → ℝ) : Prop :=
  ∀ v, v ≠ 0 → ∀ h : ℝ, ∀ S : Finset V, (∀ i ∈ S, depth X v i = h) → #S ≤ d

private def residual (X : V → Fin d → ℝ) (S : Finset V) :
    ((Fin d → ℝ) × ℝ) →ₗ[ℝ] (↥S → ℝ) where
  toFun u := fun i => depth X u.1 i - u.2
  map_add' u w := by
    funext i
    simp [depth, add_mul, sum_add_distrib]
    ring
  map_smul' t u := by
    funext i
    simp [depth, mul_sub, mul_sum, mul_assoc]

/-- A nonempty set of at most d points lies on a hyperplane. The d + 1
unknowns are the normal and the level. -/
theorem hyperplane (X : V → Fin d → ℝ) {S : Finset V} (ne : S.Nonempty) (small : #S ≤ d) :
    ∃ v, v ≠ 0 ∧ ∃ h : ℝ, ∀ i ∈ S, depth X v i = h := by
  have fail : ¬ Function.Injective (residual X S) := by
    intro inj
    have bad := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe,
      Fintype.card_fin, Module.finrank_self] at bad
    omega
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨u, w, eq, diff⟩ := fail
  let t := u - w
  have zero : residual X S t = 0 := by
    unfold t
    rw [map_sub, eq, sub_self]
  have level (i) (hi : i ∈ S) : depth X t.1 i = t.2 :=
    sub_eq_zero.mp (congrFun zero ⟨i, hi⟩)
  refine ⟨t.1, ?_, t.2, level⟩
  intro hv
  obtain ⟨i, hi⟩ := ne
  have ht : t.2 = 0 := by rw [← level i hi, hv]; simp [depth]
  exact diff (sub_eq_zero.mp (show t = 0 from Prod.ext hv ht))

/-- Functions of red components plus functions of blue components. -/
def sumMap (adj : V → V → Prop) (colour : V → V → Bool) :
    ((Quot (Edges adj colour true) → ℝ) × (Quot (Edges adj colour false) → ℝ)) →ₗ[ℝ]
      (V → ℝ) where
  toFun t := fun i => t.1 (Quot.mk _ i) + t.2 (Quot.mk _ i)
  map_add' p q := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    abel
  map_smul' t p := by
    funext i
    simp [mul_add]

/-- In the kernel, the red coordinate is constant along every edge,
including the blue edges. The blue coordinate is its negative. -/
private def kernelEquiv (reach : ∀ i j, Relation.ReflTransGen adj i j) (a : V)
    (colour : V → V → Bool) : LinearMap.ker (sumMap adj colour) ≃ₗ[ℝ] ℝ where
  toFun t := t.val.1 (Quot.mk _ a)
  invFun c := ⟨(fun _ => c, fun _ => -c), by
    rw [LinearMap.mem_ker]
    funext i
    exact add_neg_cancel c⟩
  left_inv t := by
    have zero (i) : t.val.1 (Quot.mk _ i) + t.val.2 (Quot.mk _ i) = 0 :=
      congrFun (LinearMap.mem_ker.mp t.property) i
    have fixed (j) : t.val.1 (Quot.mk _ a) = t.val.1 (Quot.mk _ j) := by
      induction reach a j with
      | refl => rfl
      | @tail i j _ e ih =>
        apply ih.trans
        cases h : colour i j
        · have eq := congrArg t.val.2 (Quot.sound (show Edges adj colour false i j from ⟨e, h⟩))
          linarith only [eq, zero i, zero j]
        · exact congrArg t.val.1 (Quot.sound ⟨e, h⟩)
    apply Subtype.ext
    apply Prod.ext
    · funext r
      obtain ⟨i, rfl⟩ := Quot.mk_surjective r
      exact fixed i
    · funext b
      obtain ⟨i, rfl⟩ := Quot.mk_surjective b
      change -t.val.1 (Quot.mk _ a) = t.val.2 (Quot.mk _ i)
      linarith only [fixed i, zero i]
  right_inv c := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype V]

private theorem card_quot (r : V → V → Prop) [Fintype (Quot r)] :
    Fintype.card (Quot r) = components r := by
  classical
  have all : univ.image (Quot.mk r) = univ := by
    ext x
    obtain ⟨i, rfl⟩ := Quot.mk_surjective x
    exact iff_of_true (mem_image_of_mem _ (mem_univ i)) (mem_univ _)
  unfold components
  rw [all, card_univ]

/-- The sum has dimension r + b − 1. The one lost degree of freedom is
adding a common constant on red and subtracting it on blue. -/
theorem sum_dimension (reach : ∀ i j, Relation.ReflTransGen adj i j) (a : V)
    (colour : V → V → Bool) :
    Module.finrank ℝ (LinearMap.range (sumMap adj colour)) + 1 =
      components (Edges adj colour true) + components (Edges adj colour false) := by
  classical
  letI : Fintype (Quot (Edges adj colour true)) :=
    Fintype.ofSurjective (Quot.mk _) Quot.mk_surjective
  letI : Fintype (Quot (Edges adj colour false)) :=
    Fintype.ofSurjective (Quot.mk _) Quot.mk_surjective
  have eq := (sumMap adj colour).finrank_range_add_finrank_ker
  rw [(kernelEquiv reach a colour).finrank_eq, Module.finrank_self,
    Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, card_quot, card_quot] at eq
  exact eq

/-- For every eligible colouring in the indicated dimension range, the
viewing map to the quotient by the component sum has trivial kernel. -/
def Transverse (adj : V → V → Prop) (X : V → Fin d → ℝ) : Prop :=
  ∀ colour : V → V → Bool, (∀ i j, colour i j = colour j i) →
    1 < components (Edges adj colour true) → 1 < components (Edges adj colour false) →
    d + Module.finrank ℝ (LinearMap.range (sumMap adj colour)) ≤ Fintype.card V →
    ∀ v, depth X v ∈ LinearMap.range (sumMap adj colour) → v = 0

private theorem disconnected {r : V → V → Prop} {f : V → ℝ} (varies : Varies f)
    (const : ∀ i j, r i j → f i = f j) : 1 < components r := by
  classical
  obtain ⟨a, b, diff⟩ := varies
  let g : Quot r → ℝ := Quot.lift f (fun {_ _} e => const _ _ e)
  unfold components
  exact one_lt_card_iff.mpr ⟨_, _, mem_image_of_mem _ (mem_univ a),
    mem_image_of_mem _ (mem_univ b), fun eq => diff (congrArg g eq)⟩

/-- Every nontrivial rival yields a colouring with two disconnected
colours and puts the original depths in the component sum. -/
theorem colouring_of_rival (obs : SameDifferences adj z w) (nt : Nontrivial z w) :
    ∃ colour : V → V → Bool, (∀ i j, colour i j = colour j i) ∧
      1 < components (Edges adj colour true) ∧ 1 < components (Edges adj colour false) ∧
      z ∈ LinearMap.range (sumMap adj colour) := by
  classical
  let p := fun i => (z i + w i) / 2
  let q := fun i => (z i - w i) / 2
  have hz (i) : z i = p i + q i := by unfold p q; linarith
  have hw (i) : w i = p i - q i := by unfold p q; linarith
  obtain ⟨vp, vq⟩ := (nontrivial_iff_varies hz hw).mp nt
  let colour := fun i j => decide (p i = p j)
  have red (i j) (e : Edges adj colour true i j) : p i = p j := of_decide_eq_true e.2
  have blue (i j) (e : Edges adj colour false i j) : q i = q j := by
    have diff : p i ≠ p j := of_decide_eq_false e.2
    have eq := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (obs i j e.1)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with pos | neg
    · unfold delta at pos
      linarith only [pos, hz i, hz j, hw i, hw j]
    · unfold delta at neg
      exact (diff (by linarith only [neg, hz i, hz j, hw i, hw j])).elim
  refine ⟨colour, ?_, disconnected vp red, disconnected vq blue, ?_⟩
  · intro i j
    simp [colour, eq_comm]
  · exact ⟨(Quot.lift p (fun {_ _} e => red _ _ e), Quot.lift q (fun {_ _} e => blue _ _ e)),
      funext fun i => (hz i).symm⟩

/-- Connectivity supplies the dimension inequality for every colouring
coming from a rival. Transversality then rules out its viewing direction. -/
theorem all_views_of_connectivity (reach : ∀ i j, Relation.ReflTransGen adj i j)
    (trans : Transverse adj X) (conn : ∀ D side, Separates adj D side → d < #D) :
    AllViews adj X := by
  intro v ne w obs nt
  obtain ⟨colour, symm, hr, hb, mem⟩ := colouring_of_rival obs nt
  have bound := (connectivity_threshold reach d).mp conn colour symm hr hb
  have nonempty : Nonempty V := by
    by_contra none
    exact nt.1 ⟨0, fun i => (none ⟨i⟩).elim⟩
  obtain ⟨a⟩ := nonempty
  have dim := sum_dimension reach a colour
  exact ne (trans colour symm hr hb (by omega) v mem)

/-- Extend a small set to d vertices while avoiding two witnesses.
Affine general position forces both witnesses off any resulting plane. -/
theorem flatten_avoiding (general : AffineGeneral X) (large : d + 2 ≤ Fintype.card V)
    {D : Finset V} (ne : D.Nonempty) (small : #D ≤ d)
    {a b : V} (ha : a ∉ D) (hb : b ∉ D) :
    ∃ v, v ≠ 0 ∧ ∃ h : ℝ, (∀ i ∈ D, depth X v i = h) ∧
      depth X v a ≠ h ∧ depth X v b ≠ h := by
  classical
  let U := (univ : Finset V) \ {a, b}
  have sub : D ⊆ U := by
    intro i hi
    have ia : i ≠ a := fun h => ha (h ▸ hi)
    have ib : i ≠ b := fun h => hb (h ▸ hi)
    simp [U, ia, ib]
  have enough : d ≤ #U := by
    have size : #U + #({a, b} : Finset V) = Fintype.card V :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have pair : #({a, b} : Finset V) ≤ 2 := card_le_two
    omega
  obtain ⟨S, ds, su, size⟩ := exists_subsuperset_card_eq sub small enough
  obtain ⟨v, hv, h, onPlane⟩ := hyperplane X (ne.mono ds) size.le
  have off (i) (outside : i ∉ U) : depth X v i ≠ h := by
    intro eq
    have bad := general v hv h (insert i S) (by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact eq
      · exact onPlane j hj)
    rw [card_insert_of_notMem (fun hi => outside (su hi))] at bad
    omega
  exact ⟨v, hv, h, fun i hi => onPlane i (ds hi), off a (by simp [U]), off b (by simp [U])⟩

omit [Fintype V] in
private theorem cut_nonempty (reach : ∀ i j, Relation.ReflTransGen adj i j)
    {D : Finset V} {side : V → Bool} (cut : Separates adj D side) : D.Nonempty := by
  obtain ⟨⟨a, _, sa⟩, ⟨b, _, sb⟩, keep⟩ := cut
  by_contra none
  have outside (i) : i ∉ D := fun hi => none ⟨i, hi⟩
  have fixed (j) : side a = side j := by
    induction reach a j with
    | refl => rfl
    | tail _ e ih => exact ih.trans (keep _ _ e (outside _) (outside _))
  have eq := fixed b
  simp [sa, sb] at eq

omit [Fintype V] in
/-- A flat separator with a surviving witness off its level on each side
gives a nontrivial rival by reflecting one shore. -/
theorem rival_of_flat_cut {D : Finset V} {side : V → Bool} {h : ℝ}
    (cut : Separates adj D side) (ne : D.Nonempty) (level : ∀ i ∈ D, z i = h)
    (active : ∀ b, ∃ i, side i = b ∧ z i ≠ h) :
    SameDifferences adj z (flip side z h) ∧ Nontrivial z (flip side z h) := by
  obtain ⟨a, ha⟩ := ne
  have form (i) : flip side z h i = flip side z h i + 0 := (add_zero _).symm
  refine ⟨?_, (flip_nontrivial_iff (level a ha) form).mpr active⟩
  intro i j e
  apply (sq_eq_sq_iff_abs_eq_abs _ _).mp
  apply sq_eq_sq_iff_eq_or_eq_neg.mpr
  unfold delta ProjectedTurns.flip
  cases hi : side i <;> cases hj : side j <;> simp
  all_goals
    have incident : i ∈ D ∨ j ∈ D := by
      by_contra! outside
      have eq := cut.2.2 i j e outside.1 outside.2
      simp [hi, hj] at eq
    rcases incident with di | dj
    · have eq := level i di
      solve | left; linarith | right; linarith
    · have eq := level j dj
      solve | left; linarith | right; linarith

theorem connectivity_of_all_views (reach : ∀ i j, Relation.ReflTransGen adj i j)
    (large : d + 2 ≤ Fintype.card V) (general : AffineGeneral X) (unique : AllViews adj X) :
    ∀ D side, Separates adj D side → d < #D := by
  intro D side cut
  by_contra! small
  have ne := cut_nonempty reach cut
  obtain ⟨a, ha, sa⟩ := cut.1
  obtain ⟨b, hb, sb⟩ := cut.2.1
  obtain ⟨v, hv, h, level, offA, offB⟩ := flatten_avoiding general large ne small ha hb
  obtain ⟨obs, nt⟩ := rival_of_flat_cut cut ne level (by
    intro bit
    cases bit
    · exact ⟨b, sb, offB⟩
    · exact ⟨a, sa, offA⟩)
  exact unique v hv _ obs nt

/-- Under the two stated position hypotheses, uniqueness in every view
is equivalent to (d + 1)-vertex-connectivity. -/
theorem all_views_iff_connectivity (reach : ∀ i j, Relation.ReflTransGen adj i j)
    (large : d + 2 ≤ Fintype.card V) (general : AffineGeneral X) (trans : Transverse adj X) :
    AllViews adj X ↔ ∀ D side, Separates adj D side → d < #D :=
  ⟨connectivity_of_all_views reach large general, all_views_of_connectivity reach trans⟩

/-- For a fixed projected pair of coordinates in each view, local metrics
use the square of the bond graph. The coordinates cancel, so one may take
any choice of projected axes. -/
theorem gram_all_views_iff_connectivity (reach : ∀ i j, Relation.ReflTransGen adj i j)
    (large : d + 2 ≤ Fintype.card V) (general : AffineGeneral X)
    (trans : Transverse (Square adj) X) (x y : (Fin d → ℝ) → V → ℝ) :
    (∀ v, v ≠ 0 → ∀ w, SameReadings adj (x v) (y v) (depth X v) w →
      ¬ Nontrivial (depth X v) w) ↔
      ∀ D side, Separates (Square adj) D side → d < #D := by
  have reachSq (i j) : Relation.ReflTransGen (Square adj) i j :=
    Relation.ReflTransGen.mono (fun _ _ e => Or.inl e) (reach i j)
  rw [← all_views_iff_connectivity reachSq large general trans]
  simp only [AllViews, SameDifferences, same_iff_square, sq_eq_sq_iff_abs_eq_abs]

/-- Simultaneous existence for any finite family of fixed subspaces. Each
new column avoids all eligible subspaces. Enlarge each by its span before
choosing the remaining columns. -/
theorem simultaneous (d : ℕ) :
    ∀ {I : Type*} [Finite I] (P : I → Submodule ℝ (V → ℝ)),
    ∃ X : V → Fin d → ℝ, ∀ i, d + Module.finrank ℝ (P i) ≤ Fintype.card V →
      ∀ v, depth X v ∈ P i → v = 0 := by
  classical
  induction d with
  | zero =>
    intro I _ P
    exact ⟨0, fun _ _ v _ => funext fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro I _ P
    let J := {i : I // d + 1 + Module.finrank ℝ (P i) ≤ Fintype.card V}
    have proper (j : J) : P j.val ≠ ⊤ := by
      intro top
      have bound := j.property
      rw [top, finrank_top, Module.finrank_pi] at bound
      omega
    obtain ⟨u, avoid⟩ :=
      Submodule.exists_forall_notMem_of_forall_ne_top (fun j : J => P j.val) proper
    let L := Submodule.span ℝ ({u} : Set (V → ℝ))
    let Q := fun j : J => P j.val ⊔ L
    obtain ⟨Y, good⟩ := ih Q
    let X := fun i : V => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) (u i) (Y i)
    refine ⟨X, ?_⟩
    intro i bound v mem
    let j : J := ⟨i, bound⟩
    have dimL : Module.finrank ℝ L ≤ 1 := by
      simpa [L] using (finrank_span_le_card (R := ℝ) ({u} : Set (V → ℝ)))
    have dimQ : d + Module.finrank ℝ (Q j) ≤ Fintype.card V := by
      have le : Module.finrank ℝ (Q j) ≤ Module.finrank ℝ (P i) + Module.finrank ℝ L :=
        Submodule.finrank_add_le_finrank_add_finrank (P i) L
      omega
    let tail := fun k : Fin d => v k.succ
    have decomp : depth X v = v 0 • u + depth Y tail := by
      funext a
      simp [depth, X, Fin.sum_univ_succ, tail]
    rw [decomp] at mem
    have left : P i ≤ Q j := le_sup_left
    have right : L ≤ Q j := le_sup_right
    have hu : u ∈ Q j := right (Submodule.subset_span (Set.mem_singleton _))
    have rest : depth Y tail ∈ Q j := by
      simpa using (Q j).sub_mem (left mem) ((Q j).smul_mem (v 0) hu)
    have zero := good j dimQ tail rest
    have head : v 0 = 0 := by
      rw [zero] at mem
      have hz : depth Y 0 = 0 := by funext a; simp [depth]
      rw [hz, add_zero] at mem
      by_contra diff
      exact avoid j (((P i).smul_mem_iff diff).mp mem)
    funext k
    refine Fin.cases head ?_ k
    intro l
    exact congrFun zero l

/-- The range consists of depths taking one common value on S. -/
private def flatMap [DecidableEq V] (S : Finset V) :
    ((↥(univ \ S : Finset V) → ℝ) × ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u := fun i => if h : i ∈ (univ \ S : Finset V) then u.1 ⟨i, h⟩ else u.2
  map_add' u w := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  map_smul' t u := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]

private theorem flat_bound [DecidableEq V] {S : Finset V} (big : d < #S) :
    d + Module.finrank ℝ (LinearMap.range (flatMap S)) ≤ Fintype.card V := by
  have le := (flatMap S).finrank_range_le
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe, Module.finrank_self] at le
  have size : #(univ \ S) + #S = Fintype.card V := card_sdiff_add_card_eq_card (subset_univ S)
  omega

private theorem flat_mem [DecidableEq V] {S : Finset V} {h : ℝ} (level : ∀ i ∈ S, z i = h) :
    z ∈ LinearMap.range (flatMap S) := by
  refine ⟨(fun i => z i.val, h), ?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp [flatMap, hi, level i hi]
  · simp [flatMap, hi]

/-- Both position hypotheses can hold simultaneously, even if the graph
is chosen after the placement. The family consists of all subsets and
all pairs of an adjacency relation and an edge colouring. -/
theorem exists_general_placement (V : Type*) [Fintype V] (d : ℕ) :
    ∃ X : V → Fin d → ℝ, AffineGeneral X ∧ ∀ adj, Transverse adj X := by
  classical
  let I := (Finset V) ⊕ ((V → V → Prop) × (V → V → Bool))
  let P : I → Submodule ℝ (V → ℝ) := Sum.elim
    (fun S => LinearMap.range (flatMap S)) (fun t => LinearMap.range (sumMap t.1 t.2))
  obtain ⟨X, avoid⟩ := simultaneous d P
  refine ⟨X, ?_, ?_⟩
  · intro v ne h S level
    by_contra! big
    exact ne (avoid (.inl S) (flat_bound big) v (flat_mem level))
  · intro adj colour _ _ _ bound
    exact avoid (.inr (adj, colour)) bound

/-- One placement realizes the equivalence for all connected graphs of
this order, without any geometric assumptions on the input graph. -/
theorem exists_universal_placement (V : Type*) [Fintype V] (d : ℕ)
    (large : d + 2 ≤ Fintype.card V) :
    ∃ X : V → Fin d → ℝ, AffineGeneral X ∧
      ∀ adj : V → V → Prop, (∀ i j, Relation.ReflTransGen adj i j) →
        (AllViews adj X ↔ ∀ D side, Separates adj D side → d < #D) := by
  obtain ⟨X, general, trans⟩ := exists_general_placement V d
  exact ⟨X, general, fun adj reach => all_views_iff_connectivity reach large general (trans adj)⟩

assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.hyperplane
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.sum_dimension
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.colouring_of_rival
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.all_views_of_connectivity
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.flatten_avoiding
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.rival_of_flat_cut
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.connectivity_of_all_views
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.all_views_iff_connectivity
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.gram_all_views_iff_connectivity
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.simultaneous
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.exists_general_placement
assert_kernel_only TetraStereo.Combinatorics.ProjectedConnectivity.exists_universal_placement

end

end TetraStereo.Combinatorics.ProjectedConnectivity
