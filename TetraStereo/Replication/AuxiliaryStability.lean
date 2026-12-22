import TetraStereo.Replication.AuxiliaryGrid

/-!
Defects in the origin queries. The charge for a failed midpoint is
one, even when both endpoints of the corresponding edge are selected.
-/
noncomputable section
namespace Replication.Auxiliary
open Finset

variable {k m : ℕ}

/-- A positive midpoint test on an edge, written in increasing order. -/
def faultyEdge (Q : Set (Ambient k)) (a c : Cell k m) : Prop :=
  ∃ i, level c = Function.update (level a) i (level a i + 2) ∧
    detected (query (Function.update (level a) i (level a i + 1)) 0) Q

private def score (q : Ambient k) (a : Cell k m) : ℝ :=
  value (query (level a) 0) q

/-- Strict descent when moving up, weak descent when moving down. -/
private def exitAt (q : Ambient k) (x : Cell k m) (d : Cell k m × Cell k m) : Prop :=
  (x = d.1 ∧ score q d.2 < score q d.1) ∨
  (x = d.2 ∧ score q d.1 ≤ score q d.2)

private theorem slope_le {q : Ambient k} (hn : q.1 none < 0) (i : Fin k)
    (x y z t : ℕ) (h : x ≤ z) (h' : y ≤ t) :
    q.1 (some i) - q.1 none * (Real.sqrt x + Real.sqrt y) ≤
    q.1 (some i) - q.1 none * (Real.sqrt z + Real.sqrt t) :=
  sub_le_sub_left (mul_le_mul_of_nonpos_left
    (add_le_add (Real.sqrt_le_sqrt (Nat.cast_le.mpr h))
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr h'))) hn.le) _

private theorem replace (a : Cell k m) (i : Fin k) (j : Fin m) :
    level (Function.update a i j) = Function.update (level a) i (2*j.val+1) := by
  funext t
  by_cases ht : t = i
  · subst t; simp [level]
  · simp [Function.update_of_ne ht, level]

private theorem clash {Q : Set (Ambient k)} {q : Ambient k} (hq : q ∈ Q)
    (hn : q.1 none < 0) {a c : Cell k m} (ha : score q a ≤ 0) (hc : score q c ≤ 0)
    (i : Fin k) (hac : level a i < level c i) :
    ∃ l h, faultyEdge Q l h ∧ (exitAt q a (l,h) ∨ exitAt q c (l,h)) := by
  let x := level a i
  let y := level c i
  have gap : x + 2 ≤ y := by unfold x y level; unfold level at hac; omega
  have grow (n t : ℕ) (h : n < t) : 0 < Real.sqrt t - Real.sqrt n :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr h))
  by_cases neg : q.1 (some i) - q.1 none * (Real.sqrt (x+2 : ℕ) + Real.sqrt x) < 0
  · have fall (j : ℕ) (lo : x < j) (hi : j ≤ x + 2) :
        value (query (Function.update (level a) i j) 0) q < score q a := by
      apply sub_neg.mp
      unfold score
      rw [changed]
      exact mul_neg_of_pos_of_neg (grow _ _ lo)
        ((slope_le hn i j x (x+2) x hi le_rfl).trans_lt neg)
    let j : Fin m := ⟨(a i).val + 1, by unfold level at hac; omega⟩
    let h := Function.update a i j
    have eh : level h = Function.update (level a) i (x + 2) := by
      unfold h
      rw [replace]
      have eq : 2*j.val+1 = x+2 := by dsimp [j, x, level]; omega
      rw [eq]
    refine ⟨a, h, ⟨i, eh, (detected_iff _ _).mpr ⟨q, hq, ?_⟩⟩, Or.inl (Or.inl ⟨rfl, ?_⟩)⟩
    · exact (fall (x+1) (by omega) (by omega)).le.trans ha
    · change score q h < score q a
      unfold score
      rw [eh]
      exact fall (x+2) (by omega) le_rfl
  · have fall (j : ℕ) (lo : y - 2 ≤ j) (hi : j < y) :
        value (query (Function.update (level c) i j) 0) q ≤ score q c := by
      apply sub_nonpos.mp
      unfold score
      rw [changed]
      have he := slope_le hn i (x+2) x y j gap (by omega)
      rw [add_comm (Real.sqrt (y : ℝ))] at he
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sub_pos.mp (grow j y hi)).le)
        ((le_of_not_gt neg).trans he)
    let j : Fin m := ⟨(c i).val - 1, by omega⟩
    let l := Function.update c i j
    have el : level l = Function.update (level c) i (y - 2) := by
      unfold l
      rw [replace]
      have eq : 2*j.val+1 = y-2 := by dsimp [j, y, level]; unfold level at hac; omega
      rw [eq]
    have el' : level c = Function.update (level l) i (level l i + 2) := by
      rw [el, Function.update_self, Nat.sub_add_cancel (by omega : 2 ≤ y),
        Function.update_idem]
      exact (Function.update_eq_self i (level c)).symm
    refine ⟨l, c, ⟨i, el', (detected_iff _ _).mpr ⟨q, hq, ?_⟩⟩, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
    · rw [el, Function.update_self, Function.update_idem]
      exact (fall (y-2+1) (by omega) (by omega)).trans hc
    · change score q l ≤ score q c
      unfold score
      rw [el]
      exact fall (y-2) le_rfl (by omega)

private theorem different {Q : Set (Ambient k)} {q : Ambient k} (hq : q ∈ Q)
    (hn : q.1 none < 0) {a c : Cell k m} (ha : score q a ≤ 0) (hc : score q c ≤ 0)
    (noa : ∀ l h, faultyEdge Q l h → ¬exitAt q a (l,h))
    (noc : ∀ l h, faultyEdge Q l h → ¬exitAt q c (l,h)) : a = c := by
  funext i
  rcases lt_trichotomy (level a i) (level c i) with lt | eq | gt
  · obtain ⟨l, h, he, collide⟩ := clash hq hn ha hc i lt
    exact (collide.elim (noa l h he) (noc l h he)).elim
  · unfold level at eq
    exact Fin.ext (by omega)
  · obtain ⟨l, h, he, collide⟩ := clash hq hn hc ha i gt
    exact (collide.elim (noc l h he) (noa l h he)).elim

private theorem one_exit {q r : Ambient k} {a c : Cell k m} {d : Cell k m × Cell k m}
    (hq : score q a ≤ score r a) (hr : score r c ≤ score q c)
    (ha : exitAt q a d) (hc : exitAt r c d) : a = c := by
  rcases ha with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hc with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · rfl
  · linarith
  · linarith
  · rfl

private theorem charge {G : Finset (Cell k m)} {Q : Finset (Ambient k)}
    {D : Finset (Cell k m × Cell k m)}
    (cells : ∀ a ∈ G, detected (query (level a) 0) Q ∧ ¬detected (query (level a) 1) Q)
    (edges : ∀ l h, faultyEdge Q l h → (l,h) ∈ D) :
    G.card ≤ Q.card + D.card := by
  classical
  have best (a : G) : ∃ q : Q, score q.val a.val ≤ 0 ∧ q.val.1 none < 0 ∧
      ∀ r : Q, score q.val a.val ≤ score r.val a.val := by
    obtain ⟨on, off⟩ := cells a.val a.property
    obtain ⟨u, hu, h⟩ := (detected_iff _ _).mp on
    obtain ⟨q, hq, he⟩ := exists_min_image Q (fun q => score q a.val) ⟨u, hu⟩
    have hv := (he u hu).trans h
    refine ⟨⟨q, hq⟩, hv, ?_, fun r => he r.val r.property⟩
    change q.1 none < 0
    by_contra! hn
    apply off
    apply (detected_iff _ _).mpr
    refine ⟨q, hq, ?_⟩
    rw [shifted]
    exact (sub_le_self _ hn).trans hv
  choose w hw using best
  let mark : G → Q ⊕ D → Prop := fun a token =>
    match token with
    | .inl q => q = w a ∧ ∀ l h, faultyEdge Q l h → ¬exitAt (w a).val a.val (l,h)
    | .inr e => exitAt (w a).val a.val e.val
  have chooseToken (a : G) : ∃ t, mark a t := by
    by_cases he : ∃ l h, faultyEdge Q l h ∧ exitAt (w a).val a.val (l,h)
    · obtain ⟨l, h, hd, hx⟩ := he
      exact ⟨.inr ⟨(l,h), edges l h hd⟩, hx⟩
    · exact ⟨.inl (w a), rfl, fun l h hd hx => he ⟨l,h,hd,hx⟩⟩
  choose f hf using chooseToken
  have inj : Function.Injective f := by
    intro a c eq
    have ha := hf a
    rw [eq] at ha
    have hc := hf c
    have aa := hw a
    have cc := hw c
    apply Subtype.ext
    cases he : f c with
    | inl q =>
        rw [he] at ha hc
        obtain ⟨qa, noa⟩ := ha
        obtain ⟨qc, noc⟩ := hc
        have ww : w a = w c := qa.symm.trans qc
        rw [ww] at aa noa
        exact different (w c).property aa.2.1 aa.1 cc.1 noa noc
    | inr d =>
        rw [he] at ha hc
        exact one_exit (aa.2.2 (w c)) (cc.2.2 (w a)) (d := d.val) ha hc
  simpa using Fintype.card_le_of_injective f inj

/-- Any set of exceptional centres and any cover of the positive midpoint
tests pay one unit per exception. The competing points need not be tangents. -/
theorem robust_cost {B S : Finset (Cell k m)} {Q : Finset (Ambient k)}
    {D : Finset (Cell k m × Cell k m)}
    (cells : ∀ a ∈ B, a ∉ S →
      detected (query (level a) 0) Q ∧ ¬detected (query (level a) 1) Q)
    (edges : ∀ l h, faultyEdge Q l h → (l,h) ∈ D) :
    B.card ≤ Q.card + S.card + D.card := by
  classical
  have h : (B \ S).card ≤ Q.card + D.card :=
    charge (fun a ha => (mem_sdiff.mp ha).elim (cells a)) edges
  have hsub : B ⊆ (B \ S) ∪ S := by
    intro x hx
    by_cases hs : x ∈ S
    · exact mem_union_right _ hs
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hs⟩)
  have hb := (card_le_card hsub).trans (card_union_le _ _)
  omega

#print axioms robust_cost

end Replication.Auxiliary
