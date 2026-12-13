import TetraStereo.Combinatorics.ProjectedPairs

/-! # Relative depth signs on two marked cliques

A clique has one common sign relating its internal increments in two
compatible lifts. A flat clique permits either sign. We ask whether one
sign works on both cliques. If not, a prescribed pair of vertices, one
from each clique, can seed the two shores in the component-count argument.
Conversely a small separator allows a reflection reversing just one of
the two local signs. Clique size and affine general position guarantee
that each marked set carries a nonzero depth increment.
-/

namespace TetraStereo.Combinatorics.ProjectedHands

open Finset Module ProjectedTurns TwoColourSeparation ProjectedConnectivity ProjectedPairs

variable {V : Type*} {H B : V → V → Prop} {L R : Finset V} {u w : V → ℝ}
  {d : ℕ} {X : V → Fin d → ℝ}

def Clique (H : V → V → Prop) (L : Finset V) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, i ≠ j → H i j

def LocalSign (L : Finset V) (u w : V → ℝ) (bit : Bool) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, delta w i j = if bit then delta u i j else -delta u i j

def Opposite (L R : Finset V) (u w : V → ℝ) : Prop :=
  ¬ ∃ bit, LocalSign L u w bit ∧ LocalSign R u w bit

def MarkedCut (H : V → V → Prop) (L R : Finset V) (D : Finset V) (side : V → Bool) : Prop :=
  Separates H D side ∧ (∃ a ∈ L, a ∉ D ∧ side a = true) ∧
    (∃ b ∈ R, b ∉ D ∧ side b = false)

def Ambiguous (B H : V → V → Prop) (X : V → Fin d → ℝ) (L R : Finset V) : Prop :=
  ∃ v, v ≠ 0 ∧ ∃ u w, SameDifferences B (depth X v) u ∧ SameDifferences B (depth X v) w ∧
    SameDifferences H u w ∧ Opposite L R u w

section Labels

variable {P Q : Type*} {p : V → P} {q : V → Q} {a b : V} {U : Finset V}
  [DecidableEq P] [DecidableEq Q]

/-- Assign a side to each label. Keep two specified pairs on opposite
shores, and count each new label against a retained vertex. -/
private def Painted (p : V → P) (q : V → Q) (a b : V) (U : Finset V) : Prop :=
  a ∈ U ∧ b ∈ U ∧ #(U.image p) + #(U.image q) ≤ #U + 2 ∧
    ∃ f : P → Bool, ∃ g : Q → Bool, f (p a) = true ∧ f (p b) = false ∧
      ∀ i ∈ U, f (p i) = g (q i)

private theorem switch (h : Painted p q a b U) : Painted q p a b U := by
  obtain ⟨ha, hb, bound, f, g, sa, sb, agree⟩ := h
  exact ⟨ha, hb, by omega, g, f, (agree a ha).symm.trans sa,
    (agree b hb).symm.trans sb, fun i hi => (agree i hi).symm⟩

variable [DecidableEq V]

private theorem seed (hp : p a ≠ p b) (hq : q a ≠ q b) : Painted p q a b {a, b} := by
  have ne : a ≠ b := fun h => hp (congrArg p h)
  refine ⟨by simp, by simp, ?_, fun r => decide (r = p a), fun s => decide (s = q a),
    by simp, by simp [hp.symm], ?_⟩
  · have size : #({a, b} : Finset V) = 2 := by simp [ne]
    exact (Nat.add_le_add card_image_le card_image_le).trans (by omega)
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [hp.symm, hq.symm]

private theorem extend (h : Painted p q a b U) {x : V}
    (old : p x ∈ U.image p) (fresh : q x ∉ U.image q) : Painted p q a b (insert x U) := by
  obtain ⟨ha, hb, bound, f, g, sa, sb, agree⟩ := h
  have outside : x ∉ U := fun hx => fresh (mem_image_of_mem q hx)
  refine ⟨mem_insert_of_mem ha, mem_insert_of_mem hb, ?_, f,
    fun t => if t = q x then f (p x) else g t, sa, sb, ?_⟩
  · rw [image_insert, image_insert, card_insert_of_mem old, card_insert_of_notMem fresh,
      card_insert_of_notMem outside]
    omega
  · intro i hi
    rcases mem_insert.mp hi with rfl | h
    · simp
    · have ne : q i ≠ q x := fun eq => fresh (mem_image.mpr ⟨i, h, eq⟩)
      simp only [if_neg ne, agree i h]

omit [DecidableEq V] [DecidableEq Q] in
private theorem full [Fintype V] (seen : ∀ i, p i ∈ U.image p) : univ.image p = U.image p := by
  apply Subset.antisymm
  · intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact seen i
  · exact image_mono p (subset_univ U)

/-- Unlike an unmarked separator, this retains both specified vertices.
The two labels of a must differ from the corresponding labels of b. -/
theorem pinned_separator [Fintype V] (reach : ∀ i j, Relation.ReflTransGen H i j)
    (share : ∀ i j, H i j → Shares p q i j) (hp : p a ≠ p b) (hq : q a ≠ q b) :
    ∃ D side, Separates H D side ∧ a ∉ D ∧ side a = true ∧ b ∉ D ∧ side b = false ∧
      #D + #(univ.image p) + #(univ.image q) ≤ Fintype.card V + 2 := by
  classical
  let family := (univ : Finset V).powerset.filter (Painted p q a b)
  have eligible (W) : W ∈ family ↔ Painted p q a b W := by simp [family]
  have ne : family.Nonempty := ⟨_, (eligible _).mpr (seed hp hq)⟩
  obtain ⟨U, hu, best⟩ := exists_max_image family Finset.card ne
  have good := (eligible U).mp hu
  have maximal (x) (h : Painted p q a b (insert x U)) : x ∈ U := by
    by_contra outside
    have bad := best _ ((eligible _).mpr h)
    rw [card_insert_of_notMem outside] at bad
    omega
  have both (x) : p x ∈ U.image p ↔ q x ∈ U.image q := by
    constructor
    · intro old
      by_contra fresh
      exact fresh (mem_image_of_mem q (maximal x (extend good old fresh)))
    · intro old
      by_contra fresh
      exact fresh (mem_image_of_mem p (maximal x (switch (extend (switch good) old fresh))))
  have seen (j) : p j ∈ U.image p ∧ q j ∈ U.image q := by
    induction reach a j with
    | refl => exact ⟨mem_image_of_mem _ good.1, mem_image_of_mem _ good.1⟩
    | @tail i j _ e ih =>
      rcases share i j e with eq | eq
      · have m : p j ∈ U.image p := eq ▸ ih.1
        exact ⟨m, (both j).mp m⟩
      · have m : q j ∈ U.image q := eq ▸ ih.2
        exact ⟨(both j).mpr m, m⟩
  obtain ⟨ha, hb, bound, f, g, sa, sb, agree⟩ := good
  have ad : a ∉ univ \ U := by simp [ha]
  have bd : b ∉ univ \ U := by simp [hb]
  refine ⟨univ \ U, fun i => f (p i), ⟨⟨a, ad, sa⟩, ⟨b, bd, sb⟩, ?_⟩, ad, sa, bd, sb, ?_⟩
  · intro i j e hi hj
    simp at hi hj
    rcases share i j e with eq | eq
    · exact congrArg f eq
    · exact (agree i hi).trans ((congrArg g eq).trans (agree j hj).symm)
  · rw [full (U := U) (p := p) (fun i => (seen i).1),
      full (U := U) (p := q) (fun i => (seen i).2)]
    have size : #(univ \ U) + #U = Fintype.card V := card_sdiff_add_card_eq_card (subset_univ U)
    omega

end Labels

private theorem local_of_pairs
    (obs : ∀ i ∈ L, ∀ j ∈ L, |delta w i j| = |delta u i j|) :
    ∃ bit, LocalSign L u w bit := by
  by_cases keep : ∀ i ∈ L, ∀ j ∈ L, delta w i j = delta u i j
  · exact ⟨true, keep⟩
  push Not at keep
  obtain ⟨a, ha, b, hb, diff⟩ := keep
  have pm (i) (hi : i ∈ L) (j) (hj : j ∈ L) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_eq_sq_iff_abs_eq_abs _ _).mpr (obs i hi j hj))
  have rev (i) (hi : i ∈ L) : delta w a i = -delta u a i := by
    rcases pm a ha i hi with pos | neg
    · rcases pm b hb i hi with pos' | neg'
      · exact (diff (by unfold delta at pos pos' ⊢; linarith)).elim
      · have ab := (pm a ha b hb).resolve_left diff
        unfold delta at ab neg' ⊢
        linarith only [ab, neg']
    · exact neg
  refine ⟨false, ?_⟩
  intro i hi j hj
  have fi := rev i hi
  have fj := rev j hj
  change delta w i j = -delta u i j
  unfold delta at fi fj ⊢
  linarith only [fi, fj]

private theorem clique_pairs (cl : Clique H L) (obs : SameDifferences H u w) :
    ∀ i ∈ L, ∀ j ∈ L, |delta w i j| = |delta u i j| := by
  intro i hi j hj
  by_cases eq : i = j
  · simp [delta, eq]
  · exact obs i j (cl i hi j hj eq)

theorem clique_sign (cl : Clique H L) (obs : SameDifferences H u w) :
    ∃ bit, LocalSign L u w bit :=
  local_of_pairs (clique_pairs cl obs)

/-- If every cross-pair also agreed, the union would have a single sign. -/
theorem cross_witness (cl : Clique H L) (cr : Clique H R) (obs : SameDifferences H u w)
    (opp : Opposite L R u w) :
    ∃ a ∈ L, ∃ b ∈ R, |delta w a b| ≠ |delta u a b| := by
  classical
  by_contra! all
  have pairs (i) (hi : i ∈ L ∪ R) (j) (hj : j ∈ L ∪ R) : |delta w i j| = |delta u i j| := by
    rcases mem_union.mp hi with il | ir <;> rcases mem_union.mp hj with jl | jr
    · exact clique_pairs cl obs i il j jl
    · exact all i il j jr
    · simpa only [delta, abs_sub_comm (w i) (w j), abs_sub_comm (u i) (u j)]
        using all j jl i ir
    · exact clique_pairs cr obs i ir j jr
  obtain ⟨bit, sign⟩ := local_of_pairs pairs
  exact opp ⟨bit, fun i hi j hj => sign i (mem_union_left _ hi) j (mem_union_left _ hj),
    fun i hi j hj => sign i (mem_union_right _ hi) j (mem_union_right _ hj)⟩

/-- A changed cross-distance distinguishes the chosen vertices in both
component quotients of the sign colouring. -/
private theorem marked_colouring {a b : V} (obs : SameDifferences H u w)
    (diff : |delta w a b| ≠ |delta u a b|) :
    ∃ colour : V → V → Bool, u ∈ LinearMap.range (sumMap H colour) ∧
      Quot.mk (Edges H colour true) a ≠ Quot.mk (Edges H colour true) b ∧
      Quot.mk (Edges H colour false) a ≠ Quot.mk (Edges H colour false) b := by
  classical
  let p := fun i => (u i + w i) / 2
  let q := fun i => (u i - w i) / 2
  let colour := fun i j => decide (p i = p j)
  have red (i j) (e : Edges H colour true i j) : p i = p j := of_decide_eq_true e.2
  have blue (i j) (e : Edges H colour false i j) : q i = q j := by
    have ne : p i ≠ p j := of_decide_eq_false e.2
    have pair := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (obs i j e.1)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp pair with h | h
    · unfold delta at h
      unfold q
      linarith only [h]
    · unfold delta at h
      exact (ne (by unfold p; linarith only [h])).elim
  let r : Quot (Edges H colour true) → ℝ := Quot.lift p (fun {_ _} e => red _ _ e)
  let s : Quot (Edges H colour false) → ℝ := Quot.lift q (fun {_ _} e => blue _ _ e)
  refine ⟨colour, ⟨(r, s), ?_⟩, ?_, ?_⟩
  · funext i
    change p i + q i = u i
    unfold p q
    ring
  · intro eq
    have h : p a = p b := congrArg r eq
    have flipEq : delta w a b = -delta u a b := by
      unfold p at h
      unfold delta
      linarith only [h]
    exact diff (by rw [flipEq, abs_neg])
  · intro eq
    have h : q a = q b := congrArg s eq
    apply diff
    congr 1
    unfold q at h
    unfold delta
    linarith only [h]

/-- A changed distance between any two specified vertices forces a cut
of size at most d separating those very vertices. -/
theorem cut_of_changed_pair [Fintype V] (reach : ∀ i j, Relation.ReflTransGen B i j)
    (aug : ∀ i j, B i j → H i j) (trans : PairTransverse B H X)
    {v : Fin d → ℝ} (hv : v ≠ 0) (base : SameDifferences B (depth X v) u)
    (obs : SameDifferences H u w) {a b : V} (diff : |delta w a b| ≠ |delta u a b|) :
    ∃ D side, Separates H D side ∧ a ∉ D ∧ side a = true ∧ b ∉ D ∧ side b = false ∧ #D ≤ d := by
  classical
  obtain ⟨colour, mem, red, blue⟩ := marked_colouring obs diff
  let p := Quot.mk (Edges H colour true)
  let q := Quot.mk (Edges H colour false)
  have share (i j) (e : H i j) : Shares p q i j := by
    cases h : colour i j
    · exact Or.inr (Quot.sound ⟨e, h⟩)
    · exact Or.inl (Quot.sound ⟨e, h⟩)
  have reachH (i j) := Relation.ReflTransGen.mono aug (reach i j)
  obtain ⟨D, side, cut, ha, sa, hb, sb, size⟩ := pinned_separator reachH share red blue
  refine ⟨D, side, cut, ha, sa, hb, sb, ?_⟩
  change #D + components (Edges H colour true) + components (Edges H colour false) ≤
    Fintype.card V + 2 at size
  obtain ⟨sign, bad⟩ := pullback_of_lift a base mem
  have dim := sum_dimension reachH a colour
  have le := pullback_dimension reach a sign (LinearMap.range (sumMap H colour))
  by_contra! large
  exact hv (trans a sign colour (by omega) v bad)

theorem cut_of_ambiguity [Fintype V] (reach : ∀ i j, Relation.ReflTransGen B i j)
    (aug : ∀ i j, B i j → H i j) (trans : PairTransverse B H X)
    (cl : Clique H L) (cr : Clique H R) (amb : Ambiguous B H X L R) :
    ∃ D side, MarkedCut H L R D side ∧ #D ≤ d := by
  obtain ⟨v, hv, u, w, base, _, obs, opp⟩ := amb
  obtain ⟨a, al, b, br, diff⟩ := cross_witness cl cr obs opp
  obtain ⟨D, side, cut, ha, sa, hb, sb, size⟩ :=
    cut_of_changed_pair reach aug trans hv base obs diff
  exact ⟨D, side, ⟨cut, ⟨a, al, ha, sa⟩, ⟨b, br, hb, sb⟩⟩, size⟩

section Reflection

variable {D : Finset V} {side : V → Bool} {v : Fin d → ℝ} {h : ℝ}

private theorem cut_nonempty (reach : ∀ i j, Relation.ReflTransGen H i j)
    (cut : Separates H D side) : D.Nonempty := by
  obtain ⟨⟨a, _, sa⟩, ⟨b, _, sb⟩, keep⟩ := cut
  by_contra none
  have out (i) : i ∉ D := fun hi => none ⟨i, hi⟩
  have fixed (j) : side a = side j := by
    induction reach a j with
    | refl => rfl
    | tail _ e ih => exact ih.trans (keep _ _ e (out _) (out _))
  have bad := fixed b
  simp [sa, sb] at bad

private theorem same_shore (cut : Separates H D side) (cl : Clique H L)
    {a i : V} (al : a ∈ L) (ha : a ∉ D) (il : i ∈ L) (hi : i ∉ D) : side i = side a := by
  by_cases eq : i = a
  · exact congrArg side eq
  · exact cut.2.2 i a (cl i il a al eq) hi ha

private theorem active (general : AffineGeneral X) (hv : v ≠ 0) (large : d < #L)
    (cut : Separates H D side) (level : ∀ i ∈ D, depth X v i = h)
    (cl : Clique H L) {a : V} (al : a ∈ L) (ha : a ∉ D) :
    ∃ i, side i = side a ∧ depth X v i ≠ h := by
  by_contra! flat
  apply Nat.not_le_of_lt large
  apply general v hv h L
  intro i il
  by_cases inside : i ∈ D
  · exact level i inside
  · exact flat i (same_shore cut cl al ha il inside)

private theorem reflected_sign (cut : Separates H D side) (level : ∀ i ∈ D, u i = h)
    (cl : Clique H L) {a : V} (al : a ∈ L) (ha : a ∉ D) :
    LocalSign L u (ProjectedTurns.flip side u h) (side a) := by
  have form (i) (il : i ∈ L) :
      ProjectedTurns.flip side u h i = if side a then u i else 2 * h - u i := by
    by_cases inside : i ∈ D
    · cases si : side i <;> cases sa : side a <;>
        simp [ProjectedTurns.flip, si, level i inside] <;> linarith
    · unfold ProjectedTurns.flip
      rw [same_shore cut cl al ha il inside]
  intro i il j jl
  unfold delta
  rw [form i il, form j jl]
  cases side a <;> simp

/-- Affine general position forbids a flat marked set of more than d
vertices in any nonzero direction. Its sign is therefore unambiguous. -/
theorem signs_exclusive (general : AffineGeneral X) (hv : v ≠ 0) (large : d < #L)
    (keep : LocalSign L (depth X v) w true) (rev : LocalSign L (depth X v) w false) : False := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #L by omega)
  apply Nat.not_le_of_lt large
  apply general v hv (depth X v a) L
  intro i hi
  have p := keep a ha i hi
  have n := rev a ha i hi
  simp only [if_true, Bool.false_eq_true, if_false, delta] at p n
  linarith only [p, n]

/-- The original lift and a partial reflection witness ambiguity. All
surviving vertices of a clique are on its marked shore. -/
theorem ambiguity_of_cut (reach : ∀ i j, Relation.ReflTransGen B i j)
    (aug : ∀ i j, B i j → H i j) (general : AffineGeneral X)
    (cl : Clique H L) (cr : Clique H R) (bigL : d < #L) (bigR : d < #R)
    (marked : MarkedCut H L R D side) (small : #D ≤ d) : Ambiguous B H X L R := by
  obtain ⟨cut, ⟨a, al, ha, sa⟩, ⟨b, br, hb, sb⟩⟩ := marked
  have reachH (i j) := Relation.ReflTransGen.mono aug (reach i j)
  have ne := cut_nonempty reachH cut
  obtain ⟨v, hv, h, level⟩ := hyperplane X ne small
  let w := ProjectedTurns.flip side (depth X v) h
  have live : ∀ bit, ∃ i, side i = bit ∧ depth X v i ≠ h := by
    intro bit
    cases bit
    · rw [← sb]
      exact active general hv bigR cut level cr br hb
    · rw [← sa]
      exact active general hv bigL cut level cl al ha
  have obs := (rival_of_flat_cut cut ne level live).1
  refine ⟨v, hv, depth X v, w, fun _ _ _ => rfl, fun i j e => obs i j (aug i j e), obs, ?_⟩
  have left := reflected_sign cut level cl al ha
  have right := reflected_sign cut level cr br hb
  rw [sa] at left
  rw [sb] at right
  rintro ⟨bit, l, r⟩
  cases bit
  · exact signs_exclusive general hv bigL left l
  · exact signs_exclusive general hv bigR r right

end Reflection

/-- Exact criterion for different relative signs in some view. The marked
cliques may overlap and need only be cliques of the augmented graph. -/
theorem marked_cliques_iff [Fintype V] (reach : ∀ i j, Relation.ReflTransGen B i j)
    (aug : ∀ i j, B i j → H i j) (general : AffineGeneral X) (trans : PairTransverse B H X)
    (cl : Clique H L) (cr : Clique H R) (bigL : d < #L) (bigR : d < #R) :
    Ambiguous B H X L R ↔ ∃ D side, MarkedCut H L R D side ∧ #D ≤ d := by
  constructor
  · exact cut_of_ambiguity reach aug trans cl cr
  · rintro ⟨D, side, marked, small⟩
    exact ambiguity_of_cut reach aug general cl cr bigL bigR marked small

/-- One placement works simultaneously for all choices of graphs and
both marked cliques on the same finite label set. -/
theorem exists_shared_placement (V : Type*) [Fintype V] (d : ℕ) :
    ∃ X : V → Fin d → ℝ, AffineGeneral X ∧
      ∀ B H : V → V → Prop, (∀ i j, Relation.ReflTransGen B i j) →
        (∀ i j, B i j → H i j) → ∀ L R : Finset V,
        Clique H L → Clique H R → d < #L → d < #R →
        (Ambiguous B H X L R ↔ ∃ D side, MarkedCut H L R D side ∧ #D ≤ d) := by
  obtain ⟨X, general, trans⟩ := exists_pair_placement V d
  exact ⟨X, general, fun B H reach aug _ _ cl cr l r =>
    marked_cliques_iff reach aug general (trans B H) cl cr l r⟩

/-- A specified distance can change between compatible lifts precisely
when its endpoints survive on opposite shores of a small cut. This
version does not require either endpoint to belong to a marked clique. -/
theorem changed_pair_iff [Fintype V] (reach : ∀ i j, Relation.ReflTransGen B i j)
    (aug : ∀ i j, B i j → H i j) (large : d + 2 ≤ Fintype.card V)
    (general : AffineGeneral X) (trans : PairTransverse B H X) (a b : V) :
    (∃ v, v ≠ 0 ∧ ∃ u w, SameDifferences B (depth X v) u ∧ SameDifferences B (depth X v) w ∧
      SameDifferences H u w ∧ |delta w a b| ≠ |delta u a b|) ↔
    ∃ D side, Separates H D side ∧ a ∉ D ∧ side a = true ∧ b ∉ D ∧ side b = false ∧ #D ≤ d := by
  constructor
  · rintro ⟨v, hv, u, w, base, _, obs, diff⟩
    exact cut_of_changed_pair reach aug trans hv base obs diff
  · rintro ⟨D, side, cut, ha, sa, hb, sb, small⟩
    have reachH (i j) := Relation.ReflTransGen.mono aug (reach i j)
    have ne := cut_nonempty reachH cut
    obtain ⟨v, hv, h, level, offA, offB⟩ := flatten_avoiding general large ne small ha hb
    have live : ∀ bit, ∃ i, side i = bit ∧ depth X v i ≠ h := by
      intro bit
      cases bit
      · exact ⟨b, sb, offB⟩
      · exact ⟨a, sa, offA⟩
    have obs := (rival_of_flat_cut cut ne level live).1
    refine ⟨v, hv, depth X v, ProjectedTurns.flip side (depth X v) h,
      fun _ _ _ => rfl, fun i j e => obs i j (aug i j e), obs, ?_⟩
    intro eq
    have signs := sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_eq_sq_iff_abs_eq_abs _ _).mpr eq)
    simp only [delta, ProjectedTurns.flip, sa, sb, Bool.false_eq_true, if_true, if_false] at signs
    rcases signs with keep | rev
    · exact offB (by linarith only [keep])
    · exact offA (by linarith only [rev])

assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.pinned_separator
assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.clique_sign
assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.cross_witness
assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.cut_of_changed_pair
assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.cut_of_ambiguity
assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.signs_exclusive
assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.ambiguity_of_cut
assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.marked_cliques_iff
assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.exists_shared_placement
assert_kernel_only TetraStereo.Combinatorics.ProjectedHands.changed_pair_iff

end TetraStereo.Combinatorics.ProjectedHands
