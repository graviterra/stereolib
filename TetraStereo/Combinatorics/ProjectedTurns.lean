import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import TetraStereo.KernelOnly

/-! # Depth ambiguity in one orthographic view

Keep the vertex labels and the projected coordinates x and y fixed. Compare
the Gram matrices of the outgoing bond vectors at each vertex. Diagonal
entries are squared lengths. With those lengths fixed and nonzero, the
off-diagonal entries encode the incident angles. We use products directly,
so the identities also cover zero depth changes and degenerate stars.

The two potentials are half the sum and half the difference of the depths.
Either one or the other must be constant on each closed star. For a cut
with two connected shores we also characterize all lifts with a specified
choice of signs. These are metric statements without steric restrictions.
-/

namespace TetraStereo.Combinatorics.ProjectedTurns

variable {V : Type*} {adj : V → V → Prop} {x y z w : V → ℝ}

def delta (z : V → ℝ) (i j : V) : ℝ := z j - z i

def gram (x y z : V → ℝ) (i j k : V) : ℝ :=
  delta x i j * delta x i k + delta y i j * delta y i k + delta z i j * delta z i k

def SameReadings (adj : V → V → Prop) (x y z w : V → ℝ) : Prop :=
  ∀ i j k, adj i j → adj i k → gram x y w i j k = gram x y z i j k

/-- Translations in depth and reflection followed by translation are trivial. -/
def Nontrivial (z w : V → ℝ) : Prop :=
  (¬ ∃ c : ℝ, ∀ i, w i = z i + c) ∧ (¬ ∃ c : ℝ, ∀ i, w i = c - z i)

def ConstantAt (adj : V → V → Prop) (p : V → ℝ) (i : V) : Prop :=
  ∀ j, adj i j → p j = p i

def Split (adj : V → V → Prop) (p q : V → ℝ) : Prop :=
  ∀ i, ConstantAt adj q i ∨ ConstantAt adj p i

def Varies (p : V → ℝ) : Prop := ∃ i j, p i ≠ p j

theorem edge_sign (obs : SameReadings adj x y z w) {i j : V} (e : adj i j) :
    delta w i j = delta z i j ∨ delta w i j = -delta z i j := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa only [pow_two] using add_left_cancel (obs i j j e e)

/-- A single sign suffices for the entire star, even with flat edges. -/
theorem same_iff_star_sign :
    SameReadings adj x y z w ↔
      ∀ i, (∀ j, adj i j → delta w i j = delta z i j) ∨
        (∀ j, adj i j → delta w i j = -delta z i j) := by
  constructor
  · intro obs i
    by_cases h : ∀ j, adj i j → delta w i j = delta z i j
    · exact Or.inl h
    right
    push Not at h
    obtain ⟨j, e, ne⟩ := h
    have neg := (edge_sign obs e).resolve_left ne
    have nz : delta w i j ≠ 0 := by
      intro hz
      apply ne
      linarith only [neg, hz]
    intro k f
    apply mul_left_cancel₀ nz
    have prod : delta w i j * delta w i k = delta z i j * delta z i k :=
      add_left_cancel (obs i j k e f)
    rw [prod, neg, neg_mul_neg]
  · intro signs i j k e f
    unfold gram
    rcases signs i with h | h
    · rw [h j e, h k f]
    · rw [h j e, h k f, neg_mul_neg]

/-- Equivalently, the two scalar potentials have disjoint sets of varying stars. -/
theorem same_iff_split {p q : V → ℝ}
    (hz : ∀ i, z i = p i + q i) (hw : ∀ i, w i = p i - q i) :
    SameReadings adj x y z w ↔ Split adj p q := by
  rw [same_iff_star_sign]
  constructor
  · intro signs i
    rcases signs i with h | h
    · left
      intro j e
      have he := h j e
      unfold delta at he
      linarith only [he, hz i, hz j, hw i, hw j]
    · right
      intro j e
      have he := h j e
      unfold delta at he
      linarith only [he, hz i, hz j, hw i, hw j]
  · intro split i
    rcases split i with h | h
    · left
      intro j e
      unfold delta
      linarith only [h j e, hz i, hz j, hw i, hw j]
    · right
      intro j e
      unfold delta
      linarith only [h j e, hz i, hz j, hw i, hw j]

theorem nontrivial_iff_varies {p q : V → ℝ}
    (hz : ∀ i, z i = p i + q i) (hw : ∀ i, w i = p i - q i) :
    Nontrivial z w ↔ Varies p ∧ Varies q := by
  constructor
  · rintro ⟨ht, hr⟩
    have vertex : Nonempty V := by
      by_contra hn
      exact ht ⟨0, fun i => (hn ⟨i⟩).elim⟩
    obtain ⟨a⟩ := vertex
    constructor
    · by_contra h
      unfold Varies at h
      push Not at h
      exact hr ⟨2 * p a, fun i => by linarith only [hz i, hw i, h i a]⟩
    · by_contra h
      unfold Varies at h
      push Not at h
      exact ht ⟨-2 * q a, fun i => by linarith only [hz i, hw i, h i a]⟩
  · rintro ⟨⟨a, b, hp⟩, ⟨i, j, hq⟩⟩
    constructor
    · rintro ⟨c, t⟩
      apply hq
      linarith only [hz i, hw i, t i, hz j, hw j, t j]
    · rintro ⟨c, r⟩
      apply hp
      linarith only [hz a, hw a, r a, hz b, hw b, r b]

/-- An exact existence criterion expressed entirely in terms of the original
depths. The reverse direction constructs the alternative as p − q. -/
theorem ambiguity_iff_split :
    (∃ w, SameReadings adj x y z w ∧ Nontrivial z w) ↔
      ∃ p q : V → ℝ, (∀ i, z i = p i + q i) ∧ Split adj p q ∧ Varies p ∧ Varies q := by
  constructor
  · rintro ⟨w, obs, nt⟩
    let p := fun i => (z i + w i) / 2
    let q := fun i => (z i - w i) / 2
    have hz (i) : z i = p i + q i := by unfold p q; linarith
    have hw (i) : w i = p i - q i := by unfold p q; linarith
    exact ⟨p, q, hz, (same_iff_split hz hw).mp obs, (nontrivial_iff_varies hz hw).mp nt⟩
  · rintro ⟨p, q, hz, split, varies⟩
    let w := fun i => p i - q i
    have hw (i) : w i = p i - q i := rfl
    exact ⟨w, (same_iff_split hz hw).mpr split, (nontrivial_iff_varies hz hw).mpr varies⟩

variable {side : V → Bool}

/-- True keeps the depth increments. False reverses them. A flat star can
be assigned either sign. -/
def SignedOn (adj : V → V → Prop) (side : V → Bool) (z w : V → ℝ) : Prop :=
  ∀ i j, adj i j → delta w i j = if side i then delta z i j else -delta z i j

theorem same_iff_partition :
    SameReadings adj x y z w ↔ ∃ side, SignedOn adj side z w := by
  classical
  rw [same_iff_star_sign]
  constructor
  · intro signs
    let keep := fun i => ∀ j, adj i j → delta w i j = delta z i j
    refine ⟨fun i => decide (keep i), ?_⟩
    intro i j e
    by_cases h : keep i
    · simpa only [h, decide_true, if_true] using h j e
    · simpa only [h, decide_false, Bool.false_eq_true, if_false] using
        (signs i).resolve_left h j e
  · rintro ⟨side, s⟩ i
    cases h : side i
    · right
      intro j e
      simpa only [h, Bool.false_eq_true, if_false] using s i j e
    · left
      intro j e
      simpa only [h, if_true] using s i j e

/-- Every crossing edge is flat in both realizations. -/
theorem crossing_flat (symm : Symmetric adj) (s : SignedOn adj side z w)
    {i j : V} (e : adj i j) (cross : side i ≠ side j) : z i = z j ∧ w i = w j := by
  have a := s i j e
  have b := s j i (symm e)
  cases hi : side i <;> cases hj : side j <;> simp [hi, hj, delta] at cross a b
  all_goals constructor <;> linarith only [a, b]

/-- Paths joining vertices of the same sign can stay on that shore. -/
def ConnectedShores (adj : V → V → Prop) (side : V → Bool) : Prop :=
  ∀ b i j, side i = b → side j = b →
    Relation.ReflTransGen (fun u v => adj u v ∧ side u = b ∧ side v = b) i j

def BoundaryAt (adj : V → V → Prop) (side : V → Bool) (z : V → ℝ) (h : ℝ) : Prop :=
  ∀ i j, adj i j → side i ≠ side j → z i = h ∧ z j = h

def flip (side : V → Bool) (z : V → ℝ) (h : ℝ) (i : V) : ℝ :=
  if side i then z i else 2 * h - z i

/-- Sufficiency needs no connectivity: reflect just the false shore. -/
theorem flip_signed {h c : ℝ} (boundary : BoundaryAt adj side z h)
    (form : ∀ i, w i = flip side z h i + c) : SignedOn adj side z w := by
  intro i j e
  unfold delta
  rw [form i, form j]
  by_cases eq : side i = side j
  · cases hi : side i <;> simp [flip, ← eq, hi]
  · obtain ⟨a, b⟩ := boundary i j e eq
    cases hi : side i <;> cases hj : side j <;> simp [flip, hi, hj, a, b] <;> linarith

private def offset (z w : V → ℝ) (b : Bool) (i : V) :=
  if b then w i - z i else w i + z i

private theorem offset_eq (s : SignedOn adj side z w) (b : Bool) {i j : V}
    (path : Relation.ReflTransGen (fun u v => adj u v ∧ side u = b ∧ side v = b) i j) :
    offset z w b i = offset z w b j := by
  induction path with
  | refl => rfl
  | @tail u v _ step ih =>
    apply ih.trans
    have he := s u v step.1
    rw [step.2.1] at he
    cases b <;> simp [offset, delta] at he ⊢ <;> linarith

/-- With two nonempty connected shores the local signs determine a lift up
to translation and a single reflection level shared by all crossing edges. -/
theorem signed_iff_flip (symm : Symmetric adj) (conn : ConnectedShores adj side)
    {a b : V} (ha : side a = true) (hb : side b = false) :
    SignedOn adj side z w ↔
      ∃ h c : ℝ, BoundaryAt adj side z h ∧ ∀ i, w i = flip side z h i + c := by
  constructor
  · intro s
    let c := w a - z a
    let h := (w b + z b - c) / 2
    have form (i) : w i = flip side z h i + c := by
      cases hi : side i
      · have eq := offset_eq s false (conn false b i hb hi)
        simp [offset, flip, hi, h] at eq ⊢
        linarith
      · have eq := offset_eq s true (conn true a i ha hi)
        simp [offset, flip, hi, c] at eq ⊢
        linarith
    refine ⟨h, c, ?_, form⟩
    intro i j e cross
    obtain ⟨flat, flat'⟩ := crossing_flat symm s e cross
    have fi := form i
    have fj := form j
    cases hi : side i <;> cases hj : side j <;> simp [flip, hi, hj] at cross fi fj
    all_goals constructor <;> linarith only [flat, flat', fi, fj]
  · rintro ⟨h, c, boundary, form⟩
    exact flip_signed boundary form

/-- A reflected shore gives genuine ambiguity exactly when each shore
contains a vertex away from the reflection level, provided the level is met. -/
theorem flip_nontrivial_iff {h c : ℝ} {a : V} (anchor : z a = h)
    (form : ∀ i, w i = flip side z h i + c) :
    Nontrivial z w ↔ ∀ b, ∃ i, side i = b ∧ z i ≠ h := by
  constructor
  · rintro ⟨ht, hr⟩ b
    by_contra absent
    push Not at absent
    cases b
    · apply ht
      refine ⟨c, fun i => ?_⟩
      rw [form]
      cases hi : side i
      · simp [flip, hi, absent i hi]
        linarith
      · simp [flip, hi]
    · apply hr
      refine ⟨2 * h + c, fun i => ?_⟩
      rw [form]
      cases hi : side i
      · simp [flip, hi]
        linarith
      · simp [flip, hi, absent i hi]
        linarith
  · intro active
    have fa := form a
    have wa : w a = h + c := by
      cases ha : side a <;> simp [flip, ha, anchor] at fa <;> linarith
    constructor
    · rintro ⟨d, t⟩
      obtain ⟨i, hi, ne⟩ := active false
      have fi := form i
      simp [flip, hi] at fi
      exact ne (by linarith only [wa, anchor, t a, t i, fi])
    · rintro ⟨d, r⟩
      obtain ⟨i, hi, ne⟩ := active true
      have fi := form i
      simp [flip, hi] at fi
      exact ne (by linarith only [wa, anchor, r a, r i, fi])

/-- Exact test for a prescribed cut with connected shores and a crossing
edge. In particular, two crossing edges at different levels rule it out. -/
theorem cut_ambiguity_iff (symm : Symmetric adj) (conn : ConnectedShores adj side)
    {a b : V} (e : adj a b) (ha : side a = true) (hb : side b = false) :
    (∃ w, SameReadings adj x y z w ∧ SignedOn adj side z w ∧ Nontrivial z w) ↔
      ∃ h, BoundaryAt adj side z h ∧ ∀ bit, ∃ i, side i = bit ∧ z i ≠ h := by
  have cross : side a ≠ side b := by simp [ha, hb]
  constructor
  · rintro ⟨w, _, s, nt⟩
    obtain ⟨h, c, boundary, form⟩ := (signed_iff_flip symm conn ha hb).mp s
    exact ⟨h, boundary, (flip_nontrivial_iff (boundary a b e cross).1 form).mp nt⟩
  · rintro ⟨h, boundary, active⟩
    have form (i) : flip side z h i = flip side z h i + 0 := (add_zero _).symm
    have s := flip_signed boundary form
    exact ⟨_, same_iff_partition.mpr ⟨side, s⟩, s,
      (flip_nontrivial_iff (boundary a b e cross).1 form).mpr active⟩

private theorem eq_along_path {U : Type*} {r : V → V → Prop} (f : V → U)
    (localEq : ∀ i j, r i j → f i = f j) {a b : V}
    (path : Relation.ReflTransGen r a b) : f a = f b := by
  induction path with
  | refl => rfl
  | tail _ e ih => exact ih.trans (localEq _ _ e)

/-- A crossing edge cannot be bypassed along a path whose flat crossing edges are
all at one other height. Along that path a flip at the other height
would reproduce every increment, contradicting flatness at the endpoints. -/
theorem bypass_level (symm : Symmetric adj) (s : SignedOn adj side z w)
    {a b : V} (e : adj a b) (cross : side a ≠ side b) {h : ℝ}
    {r : V → V → Prop} (sub : ∀ i j, r i j → adj i j)
    (level : ∀ i j, r i j → side i ≠ side j → z i = z j → z i = h)
    (path : Relation.ReflTransGen r a b) : z a = h := by
  have boundary : BoundaryAt r side z h := by
    intro i j edge diff
    have flat := (crossing_flat symm s (sub i j edge) diff).1
    have hi := level i j edge diff flat
    exact ⟨hi, flat.symm.trans hi⟩
  have form (i) : flip side z h i = flip side z h i + 0 := (add_zero _).symm
  have sf := flip_signed boundary form
  have off := eq_along_path (fun i => w i - flip side z h i) (by
    intro i j edge
    have eq := (s i j (sub i j edge)).trans (sf i j edge).symm
    unfold delta at eq
    linarith only [eq]) path
  obtain ⟨flat, flat'⟩ := crossing_flat symm s e cross
  cases ha : side a <;> cases hb : side b <;> simp [flip, ha, hb] at cross off
  all_goals linarith only [flat, flat', off]

/-- The graph with one undirected edge deleted. -/
def WithoutEdge (adj : V → V → Prop) (a b i j : V) : Prop :=
  adj i j ∧ ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))

/-- Uniqueness for any connected graph in which every flat edge admits a
bypass and all other flat edges lie at a single different height. This
includes cycles with zero, one, or two flat edges at distinct heights.
For a lone flat edge the height of the empty remainder is arbitrary. -/
theorem unique_of_sparse_flats (symm : Symmetric adj) (a : V)
    (reach : ∀ j, Relation.ReflTransGen adj a j)
    (bypass : ∀ i j, adj i j → z i = z j → Relation.ReflTransGen (WithoutEdge adj i j) i j)
    (sparse : ∀ i j, adj i j → z i = z j → ∃ h : ℝ, h ≠ z i ∧
      ∀ u v, WithoutEdge adj i j u v → z u = z v → z u = h)
    (obs : SameReadings adj x y z w) :
    (∀ j, w j = z j + (w a - z a)) ∨ (∀ j, w j = (w a + z a) - z j) := by
  obtain ⟨side, s⟩ := same_iff_partition.mp obs
  have agree (i j) (e : adj i j) : side i = side j := by
    by_contra cross
    have flat := (crossing_flat symm s e cross).1
    obtain ⟨h, ne, level⟩ := sparse i j e flat
    exact ne (bypass_level symm s e cross (fun _ _ edge => edge.1)
      (fun u v edge _ => level u v edge) (bypass i j e flat)).symm
  have const (j) : side a = side j := by
    induction reach j with
    | refl => rfl
    | tail _ e ih => exact ih.trans (agree _ _ e)
  have off (j) : offset z w (side a) a = offset z w (side a) j := by
    apply offset_eq s
    induction reach j with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih ⟨e, (const _).symm, (const _).symm⟩
  cases ha : side a
  · right
    intro j
    have eq := off j
    simp [offset, ha] at eq
    linarith only [eq]
  · left
    intro j
    have eq := off j
    simp [offset, ha] at eq
    linarith only [eq]

/-- For symmetric adjacency this is the graph square, with harmless loops
at vertices with neighbours. Its extra pairs share a bond centre. -/
def Square (adj : V → V → Prop) (i j : V) : Prop :=
  adj i j ∨ ∃ k, adj k i ∧ adj k j

/-- Fixed x and y cancel from the squared distance comparisons. The two
incident lengths and the squared distance across the angle recover its
inner product by polarization. -/
theorem same_iff_square :
    SameReadings adj x y z w ↔
      ∀ i j, Square adj i j → (delta w i j)^2 = (delta z i j)^2 := by
  constructor
  · intro obs i j link
    rcases link with e | ⟨k, ki, kj⟩
    · exact sq_eq_sq_iff_eq_or_eq_neg.mpr (edge_sign obs e)
    · have a := obs k i i ki ki
      have b := obs k j j kj kj
      have c := obs k i j ki kj
      unfold gram delta at a b c
      unfold delta
      linarith only [a, b, c]
  · intro sq i j k e f
    have a := sq i j (.inl e)
    have b := sq i k (.inl f)
    have c := sq j k (.inr ⟨i, e, f⟩)
    unfold delta at a b c
    unfold gram delta
    linarith only [a, b, c]

/-- A separator at one height in the square graph suffices for ambiguity.
Assign the separator vertices arbitrarily. Only one endpoint of each
crossing pair needs to lie at the level. -/
theorem square_separator_flip {h : ℝ} {a : V} (anchor : z a = h)
    (sep : ∀ i j, Square adj i j → side i ≠ side j → z i = h ∨ z j = h)
    (active : ∀ b, ∃ i, side i = b ∧ z i ≠ h) :
    SameReadings adj x y z (flip side z h) ∧ Nontrivial z (flip side z h) := by
  have form (i) : flip side z h i = flip side z h i + 0 := (add_zero _).symm
  refine ⟨same_iff_square.mpr ?_, (flip_nontrivial_iff anchor form).mpr active⟩
  intro i j link
  apply sq_eq_sq_iff_eq_or_eq_neg.mpr
  unfold delta flip
  cases hi : side i <;> cases hj : side j <;> simp
  all_goals
    rcases sep i j link (by simp [hi, hj]) with e | e
    · solve | left; linarith | right; linarith
    · solve | left; linarith | right; linarith

private theorem active_edge (symm : Symmetric adj) (a : V)
    (reach : ∀ j, Relation.ReflTransGen adj a j)
    (s : SignedOn adj side z w) (nt : Nontrivial z w) (b : Bool) :
    ∃ i j, adj i j ∧ z i ≠ z j ∧ side i = b ∧ side j = b := by
  by_contra absent
  push Not at absent
  have keep (i j) (e : adj i j) : offset z w (!b) i = offset z w (!b) j := by
    have step := s i j e
    unfold delta at step
    by_cases flat : z i = z j
    · cases b <;> cases hi : side i <;> simp [offset, hi, flat] at step ⊢ <;> linarith
    have eq : side i = side j := by
      by_contra diff
      exact flat (crossing_flat symm s e diff).1
    have diff : side i ≠ b := fun hi => absent i j e flat hi (eq.symm.trans hi)
    cases b <;> cases hi : side i <;> simp [offset, hi] at diff step ⊢ <;> linarith
  have off (j) := eq_along_path (offset z w (!b)) keep (reach j)
  cases b
  · apply nt.1
    refine ⟨w a - z a, fun j => ?_⟩
    have hj := off j
    simp [offset] at hj
    linarith
  · apply nt.2
    refine ⟨w a + z a, fun j => ?_⟩
    have hj := off j
    simp [offset] at hj
    linarith

/-- In a connected graph a nontrivial rival must preserve some nonflat
bond increment and reverse another. All four endpoints are distinct. -/
theorem four_point_obstruction (symm : Symmetric adj) (a : V)
    (reach : ∀ j, Relation.ReflTransGen adj a j)
    (obs : SameReadings adj x y z w) (nt : Nontrivial z w) :
    ∃ i j k l, adj i j ∧ adj k l ∧ z i ≠ z j ∧ z k ≠ z l ∧
      i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
      delta w i j = delta z i j ∧ delta w k l = -delta z k l := by
  obtain ⟨side, s⟩ := same_iff_partition.mp obs
  obtain ⟨i, j, e, ij, hi, hj⟩ := active_edge symm a reach s nt true
  obtain ⟨k, l, f, kl, hk, hl⟩ := active_edge symm a reach s nt false
  have ne {u v : V} (hu : side u = true) (hv : side v = false) : u ≠ v := by
    intro eq
    simp [← eq, hu] at hv
  exact ⟨i, j, k, l, e, f, ij, kl, ne hi hk, ne hi hl, ne hj hk, ne hj hl,
    by simpa [hi] using s i j e, by simpa [hk] using s k l f⟩

/-- Connectivity after deletion of any one vertex. -/
def SurvivesDeletion (adj : V → V → Prop) : Prop :=
  ∀ p i j, i ≠ p → j ≠ p →
    Relation.ReflTransGen (fun u v => adj u v ∧ u ≠ p ∧ v ≠ p) i j

private theorem crossing_away (symm : Symmetric adj) (a : V)
    (reach : ∀ j, Relation.ReflTransGen adj a j) (conn : SurvivesDeletion adj)
    (s : SignedOn adj side z w) (nt : Nontrivial z w) (p : V) :
    ∃ i j, adj i j ∧ side i = true ∧ side j = false ∧ i ≠ p ∧ j ≠ p := by
  have away (b : Bool) : ∃ i, side i = b ∧ i ≠ p := by
    obtain ⟨i, j, _, diff, hi, hj⟩ := active_edge symm a reach s nt b
    by_cases hip : i = p
    · exact ⟨j, hj, fun hjp => diff (congrArg z (hip.trans hjp.symm))⟩
    · exact ⟨i, hi, hip⟩
  obtain ⟨i, hi, ip⟩ := away true
  obtain ⟨j, hj, jp⟩ := away false
  by_contra none
  have eq := eq_along_path side (by
    intro u v edge
    obtain ⟨e, up, vp⟩ := edge
    cases hu : side u <;> cases hv : side v
    · rfl
    · exact (none ⟨v, u, symm e, hv, hu, vp, up⟩).elim
    · exact (none ⟨u, v, e, hu, hv, up, vp⟩).elim
    · rfl) (conn p i j ip jp)
  simp [hi, hj] at eq

private theorem disjoint_crossings (symm : Symmetric adj) (a : V)
    (reach : ∀ j, Relation.ReflTransGen adj a j) (conn : SurvivesDeletion adj)
    (s : SignedOn adj side z w) (nt : Nontrivial z w) :
    ∃ i j k l, adj i j ∧ adj k l ∧ side i = true ∧ side j = false ∧
      side k = true ∧ side l = false ∧ i ≠ k ∧ j ≠ l := by
  have away := crossing_away symm a reach conn s nt
  obtain ⟨i, j, e, hi, hj, _, _⟩ := away a
  obtain ⟨k, l, f, hk, hl, ki, _⟩ := away i
  by_cases jl : j = l
  · obtain ⟨m, n, g, hm, hn, _, nj⟩ := away j
    by_cases im : i = m
    · exact ⟨k, l, m, n, f, g, hk, hl, hm, hn, im ▸ ki, jl ▸ nj.symm⟩
    · exact ⟨i, j, m, n, e, g, hi, hj, hm, hn, im, nj.symm⟩
  · exact ⟨i, j, k, l, e, f, hi, hj, hk, hl, ki.symm, jl⟩

/-- In a graph that stays connected after deleting any vertex, ambiguity
requires two vertex-disjoint flat edges. Either their four endpoints are
at one height or a third undirected flat edge exists. In particular this
rules out every view with at most two flat edges and no four distinct
vertices at one height, including the case of two adjacent flat edges. -/
theorem flat_obstruction (symm : Symmetric adj) (a : V)
    (reach : ∀ j, Relation.ReflTransGen adj a j) (conn : SurvivesDeletion adj)
    (obs : SameReadings adj x y z w) (nt : Nontrivial z w) :
    ∃ i j k l, adj i j ∧ adj k l ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      z i = z j ∧ z k = z l ∧
      (z i = z k ∨ ∃ u v, u ≠ v ∧ WithoutEdge adj i j u v ∧
        WithoutEdge adj k l u v ∧ z u = z v) := by
  obtain ⟨side, s⟩ := same_iff_partition.mp obs
  obtain ⟨i, j, k, l, e, f, hi, hj, hk, hl, ik, jl⟩ :=
    disjoint_crossings symm a reach conn s nt
  have ne {u v : V} (hu : side u = true) (hv : side v = false) : u ≠ v := by
    intro eq
    simp [← eq, hu] at hv
  have ij := ne hi hj
  have jk := (ne hk hj).symm
  have cross : side i ≠ side j := by simp [hi, hj]
  have flat := (crossing_flat symm s f (by simp [hk, hl])).1
  refine ⟨i, j, k, l, e, f, ij, ik, ne hi hl, jk, jl, ne hk hl,
    (crossing_flat symm s e cross).1, flat, ?_⟩
  by_cases eq : z i = z k
  · exact Or.inl eq
  right
  by_contra none
  have path : Relation.ReflTransGen (WithoutEdge adj i j) i j := by
    apply Relation.ReflTransGen.trans (b := k)
    · refine Relation.ReflTransGen.mono ?_ (conn j i k ij jk.symm)
      rintro u v ⟨uv, uj, vj⟩
      exact ⟨uv, fun h => h.elim (fun h => vj h.2) (fun h => uj h.1)⟩
    · refine Relation.ReflTransGen.mono ?_ (conn i k j ik.symm ij.symm)
      rintro u v ⟨uv, ui, vi⟩
      exact ⟨uv, fun h => h.elim (fun h => ui h.1) (fun h => vi h.2)⟩
  apply eq
  refine bypass_level symm s e cross (fun _ _ edge => edge.1) ?_ path
  intro u v edge diff uv
  have pair : (u = k ∧ v = l) ∨ (u = l ∧ v = k) := by
    by_contra other
    exact none ⟨u, v, fun h => diff (congrArg side h), edge, ⟨edge.1, other⟩, uv⟩
  rcases pair with h | h
  · exact congrArg z h.1
  · exact (congrArg z h.1).trans flat.symm

assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.edge_sign
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.same_iff_star_sign
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.same_iff_split
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.nontrivial_iff_varies
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.ambiguity_iff_split
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.same_iff_partition
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.crossing_flat
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.flip_signed
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.signed_iff_flip
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.flip_nontrivial_iff
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.cut_ambiguity_iff
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.bypass_level
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.unique_of_sparse_flats
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.same_iff_square
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.square_separator_flip
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.four_point_obstruction
assert_kernel_only TetraStereo.Combinatorics.ProjectedTurns.flat_obstruction

end TetraStereo.Combinatorics.ProjectedTurns
