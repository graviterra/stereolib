import TetraStereo.Replication.GraphOrder

/-!
# Rounding an integer split of the forbidden lengths

Write `d i j` for the charge at i from j. An arc of multiplicity `k i j`
requires that many copies of all charges at j except the one from i,
plus one per copy. Thus charges decrease strictly as we follow predecessors.
We can direct a two-way edge either way and recompute these charges.
The weighted average of the two new costs is at most the original cost.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

namespace SplitOrder

private def input (d : I → I → ℕ) (i j : I) :=
  1 + ∑ w ∈ univ.erase i, d j w

private def Bound (k d : I → I → ℕ) : Prop :=
  ∀ i j, k i j * input d i j ≤ d i j

private def cost (c : I → ℕ) (d : I → I → ℕ) :=
  ∑ i, c i * (1 + ∑ j, d i j)

variable {k d : I → I → ℕ} {a b : I}

private lemma smaller (h : Bound k d) {i j w : I} (hk : 0 < k i j)
    (hw : w ∈ univ.erase i) : d j w < d i j := by
  have le := single_le_sum (f := d j) (fun _ _ => Nat.zero_le _) hw
  have ht := (Nat.le_mul_of_pos_left (input d i j) hk).trans (h i j)
  unfold input at ht
  omega

/-- Recompute on any subset of the original directed support. Arc
multiplicities can increase, since termination uses the original ranks. -/
private lemma solve (h : Bound k d) (t : I → I → ℕ)
    (sub : ∀ i j, 0 < t i j → 0 < k i j) :
    ∃ y : I → I → ℕ, ∀ i j, y i j = t i j * input y i j := by
  let F := fun (y : I → I → ℕ) i j => t i j * input y i j
  let Y := fun n : ℕ => F^[n] 0
  have step (n : ℕ) (i j : I) : Y (n+1) i j = t i j * input (Y n) i j := by
    simp only [Y,Function.iterate_succ_apply',F]
  have stable (n : ℕ) (i j : I) (lt : d i j < n) :
      Y (n+1) i j = Y n i j := by
    induction n generalizing i j with
    | zero => omega
    | succ n ih =>
      rw [step,step n]
      by_cases ht : 0 < t i j
      · apply congrArg (t i j * ·)
        apply congrArg (1 + ·)
        apply sum_congr rfl
        intro w hw
        exact ih j w (lt_of_lt_of_le (smaller h (sub i j ht) hw) (by omega))
      · simp [Nat.eq_zero_of_not_pos ht]
  let N := 1 + ∑ i, ∑ j, d i j
  refine ⟨Y N, fun i j => (stable N i j ?_).symm.trans (step N i j)⟩
  have le₁ := single_le_sum (s := univ) (f := d i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have le₂ := single_le_sum (s := univ) (f := fun i => ∑ j, d i j)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact lt_of_le_of_lt (le₁.trans le₂) (lt_add_of_pos_left _ one_pos)

private def direct (k : I → I → ℕ) (a b i j : I) :=
  if i = a ∧ j = b then k a b + k b a else
  if i = b ∧ j = a then 0 else k i j

omit [Fintype I] in
private lemma support (ha : 0 < k a b) (i j : I) :
    0 < direct k a b i j → 0 < k i j := by
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := h
    exact fun _ => ha
  simp only [direct,if_neg h]
  split <;> simp

/-- In the branch increasing a single arc, none of its inputs increase. -/
private lemma before (h : Bound k d) (ha : 0 < k a b)
    {y : I → I → ℕ} (hy : ∀ i j, y i j = direct k a b i j * input y i j) :
    input y a b ≤ input d a b := by
  have low (n : ℕ) (i j : I) (lt : d i j < n) (early : d i j < d a b) :
      y i j ≤ d i j := by
    induction n generalizing i j with
    | zero => omega
    | succ n ih =>
      have ne : ¬(i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; omega
      have le : direct k a b i j ≤ k i j := by
        simp only [direct,if_neg ne]
        split <;> simp
      rw [hy]
      by_cases hk : 0 < k i j
      · apply le_trans _ (h i j)
        apply Nat.mul_le_mul le
        apply Nat.add_le_add_left
        apply sum_le_sum
        intro w hw
        have small := smaller h hk hw
        exact ih j w (by omega) (by omega)
      · simp [show direct k a b i j = 0 by omega]
  apply Nat.add_le_add_left
  exact sum_le_sum fun w hw => low (d a b) b w (smaller h ha hw) (smaller h ha hw)

omit [Fintype I] [DecidableEq I] in
private lemma input_mix {p r : ℕ} {y z : I → I → ℕ} {j : I} {S : Finset I}
    (le : ∀ w ∈ S, p * y j w + r * z j w ≤ (p+r) * d j w) :
    p * (1 + ∑ w ∈ S, y j w) + r * (1 + ∑ w ∈ S, z j w) ≤
      (p+r) * (1 + ∑ w ∈ S, d j w) := by
  have t := sum_le_sum le
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at t
  simp only [Nat.mul_add,Nat.mul_one]
  omega

private lemma average (h : Bound k d) (ha : 0 < k a b) (hb : 0 < k b a)
    (ne : a ≠ b) {y z : I → I → ℕ}
    (hy : ∀ i j, y i j = direct k a b i j * input y i j)
    (hz : ∀ i j, z i j = direct k b a i j * input z i j) (i j : I) :
    k a b * y i j + k b a * z i j ≤ (k a b + k b a) * d i j := by
  suffices claim : ∀ n i j, d i j < n →
      k a b * y i j + k b a * z i j ≤ (k a b + k b a) * d i j from
    claim (d i j + 1) i j (by omega)
  intro n u v lt
  induction n generalizing u v with
  | zero => omega
  | succ n ih =>
    rw [hy,hz]
    by_cases e : u = a ∧ v = b
    · obtain ⟨rfl,rfl⟩ := e
      simp only [direct,ne,and_self,if_true,false_and,if_false,zero_mul,
        mul_zero,add_zero]
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (before h ha hy)).trans (h _ _))
    by_cases f : u = b ∧ v = a
    · obtain ⟨rfl,rfl⟩ := f
      simp only [direct,ne.symm,and_self,if_true,false_and,if_false,zero_mul,
        mul_zero,zero_add]
      rw [Nat.mul_left_comm, Nat.add_comm (k _ _)]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (before h hb hz)).trans (h _ _))
    simp only [direct,if_neg e,if_neg f]
    by_cases hk : 0 < k u v
    · rw [Nat.mul_left_comm (k a b), Nat.mul_left_comm (k b a), ← Nat.mul_add]
      apply le_trans _ (Nat.mul_le_mul_left _ (h u v))
      rw [Nat.mul_left_comm (k a b + k b a)]
      apply Nat.mul_le_mul_left
      unfold input
      apply input_mix
      intro w hw
      have small := smaller h hk hw
      exact ih v w (by omega)
    · simp [Nat.eq_zero_of_not_pos hk]

omit [DecidableEq I] in
private lemma cheaper (c : I → ℕ) {p r : ℕ} {y z : I → I → ℕ}
    (hp : 0 < p) (hr : 0 < r)
    (le : ∀ i j, p * y i j + r * z i j ≤ (p+r) * d i j) :
    cost c y ≤ cost c d ∨ cost c z ≤ cost c d := by
  have t : p * cost c y + r * cost c z ≤ (p+r) * cost c d := by
    unfold cost
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Nat.mul_left_comm p, Nat.mul_left_comm r, Nat.mul_left_comm (p+r), ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (input_mix (S := univ) fun j _ => le i j)
  by_contra! bad
  rw [Nat.add_mul] at t
  exact (not_lt_of_ge t) (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left bad.1 hp)
    (Nat.mul_lt_mul_of_pos_left bad.2 hr))

private def arcs (k : I → I → ℕ) :=
  univ.filter (fun v : I × I => 0 < k v.1 v.2)

private lemma fewer (ha : 0 < k a b) (hb : 0 < k b a) (ne : a ≠ b) :
    (arcs (direct k a b)).card < (arcs k).card := by
  have sub : arcs (direct k a b) ⊆ arcs k := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, support ha _ _ (mem_filter.mp hv).2⟩
  apply card_lt_card
  apply (ssubset_iff_of_subset sub).mpr
  exact ⟨(b,a),mem_filter.mpr ⟨mem_univ _,hb⟩,by simp [arcs,direct,ne.symm]⟩

private def Covers (G : Graph I) (k : I → I → ℕ) : Prop :=
  ∀ i j, i ≠ j → G.q i j ≤ k i j + k j i

variable {G : Graph I}

omit [Fintype I] in
private lemma covers_direct (g : Covers G k) (a b : I) :
    Covers G (direct k a b) := by
  intro i j ne
  have q := g i j ne
  by_cases e : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := e
    simpa [direct,ne.symm] using q
  by_cases f : i = b ∧ j = a
  · obtain ⟨rfl,rfl⟩ := f
    simpa [direct,ne,Nat.add_comm] using q
  have e' : ¬(j = b ∧ i = a) := fun h => e h.symm
  have f' : ¬(j = a ∧ i = b) := fun h => f h.symm
  simpa [direct,e,f,e',f'] using q

/-- Each step eliminates at least one arc and never increases the bill. -/
private lemma orient (c : I → ℕ) (g : Covers G k) (h : Bound k d) :
    ∃ t y, Covers G t ∧ Bound t y ∧ cost c y ≤ cost c d ∧
      ∀ i j, i ≠ j → 0 < t i j → t j i = 0 := by
  induction k using (measure (fun k : I → I → ℕ => (arcs k).card)).wf.induction
      generalizing d with
  | h k ih =>
    by_cases mixed : ∃ a b, a ≠ b ∧ 0 < k a b ∧ 0 < k b a
    · obtain ⟨a,b,ne,ha,hb⟩ := mixed
      obtain ⟨y,hy⟩ := solve h _ (support ha)
      obtain ⟨z,hz⟩ := solve h _ (support hb)
      rcases cheaper c ha hb (average h ha hb ne hy hz) with u|u
      · obtain ⟨t,w,ht,hw,le,pure⟩ := ih (direct k a b) (fewer ha hb ne)
          (covers_direct g a b) (show Bound (direct k a b) y from fun i j => (hy i j).ge)
        exact ⟨t,w,ht,hw,le.trans u,pure⟩
      · obtain ⟨t,w,ht,hw,le,pure⟩ := ih (direct k b a) (fewer hb ha ne.symm)
          (covers_direct g b a) (show Bound (direct k b a) z from fun i j => (hz i j).ge)
        exact ⟨t,w,ht,hw,le.trans u,pure⟩
    · refine ⟨k,d,g,h,le_rfl, fun i j ne hk => Nat.eq_zero_of_not_pos ?_⟩
      exact fun hu => mixed ⟨i,j,ne,hk,hu⟩

omit [DecidableEq I] in
private lemma rank (x : I → ℕ) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i j, x i < x j → f i < f j := by
  let e := Fintype.equivFin I
  let f := fun i => x i * Fintype.card I + (e i).val
  have inc (i j : I) (lt : x i < x j) : f i < f j := by
    have le := Nat.mul_le_mul_right (Fintype.card I) lt
    rw [Nat.succ_mul] at le
    have := (e i).isLt
    unfold f
    omega
  refine ⟨f,?_,inc⟩
  intro i j eq
  rcases lt_trichotomy (x i) (x j) with a|a|a
  · exact ((inc i j a).ne eq).elim
  · unfold f at eq
    rw [a] at eq
    exact e.injective (Fin.ext (Nat.add_left_cancel eq))
  · exact ((inc j i a).ne eq.symm).elim

private lemma ordered_bound (g : Covers G k) (h : Bound k d)
    (pure : ∀ i j, i ≠ j → 0 < k i j → k j i = 0) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, paths G f i ≤ 1 + ∑ j, d i j := by
  let t := fun i j => if 0 < k i j then d i j else 0
  let x := fun i => 1 + ∑ j, t i j
  have sub (i j) : t i j ≤ d i j := by unfold t; split <;> simp
  have pay (i j : I) (ne : i ≠ j) (hk : 0 < k i j) :
      k i j * x j ≤ t i j := by
    have z : t j i = 0 := by simp [t,pure i j ne hk]
    have eq : t i j = d i j := if_pos hk
    rw [eq]
    apply le_trans _ (h i j)
    apply Nat.mul_le_mul_left
    unfold x
    rw [← add_sum_erase univ (t j) (mem_univ i),z,zero_add]
    exact Nat.add_le_add_left (sum_le_sum fun w _ => sub j w) _
  obtain ⟨f,hf,inc⟩ := rank x
  have earlier (i j : I) (ne : i ≠ j) (hk : 0 < k i j) : f j < f i := by
    have le := (Nat.le_mul_of_pos_left _ hk).trans (pay i j ne hk)
    have ht := single_le_sum (s := univ) (f := t i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    apply inc
    exact lt_of_le_of_lt (le.trans ht) (lt_add_of_pos_left _ one_pos)
  have rows (i : I) : paths G f i ≤ x i := by
    induction i using (measure f).wf.induction with
    | h i ih =>
      rw [paths]
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro j _
      split
      · rename_i lt
        have ne : i ≠ j := fun e => lt.ne (congrArg f e.symm)
        have z := Nat.eq_zero_of_not_pos (fun u => lt.asymm (earlier j i ne.symm u))
        have q := g i j ne
        rw [z,add_zero] at q
        by_cases hk : 0 < k i j
        · exact (Nat.mul_le_mul q (ih j lt)).trans (pay i j ne hk)
        · simp [show G.q i j = 0 by omega]
      · exact Nat.zero_le _
  exact ⟨f,hf,fun i => (rows i).trans (Nat.add_le_add_left (sum_le_sum fun j _ => sub i j) _)⟩

end SplitOrder
open SplitOrder

/-- A simultaneous split yields an order of no greater total cost, for
arbitrary nonnegative integer prices on the vertices. -/
theorem split_order_weighted (G : Graph I) (d : I → I → ℕ) (c : I → ℕ)
    (hsplit : ∀ i j, i ≠ j → G.q i j ≤
      d i j / (1 + ∑ r ∈ univ.erase i, d j r) +
      d j i / (1 + ∑ r ∈ univ.erase j, d i r)) :
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * paths G f i) ≤ ∑ i, c i * (1 + ∑ j, d i j) := by
  let k := fun i j => d i j / input d i j
  have bound : Bound k d := fun i j => Nat.div_mul_le_self _ _
  obtain ⟨t,y,g,h,le,pure⟩ := orient c (G := G) (k := k) hsplit bound
  obtain ⟨f,hf,hx⟩ := ordered_bound g h pure
  exact ⟨f,hf,le_trans (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hx i)) le⟩

/-- The sum of the vertex budgets in a split certificate pays for all
directed paths of some injective ranking, including singleton paths. -/
theorem split_order (G : Graph I) (d : I → I → ℕ)
    (hsplit : ∀ i j, i ≠ j → G.q i j ≤
      d i j / (1 + ∑ r ∈ univ.erase i, d j r) +
      d j i / (1 + ∑ r ∈ univ.erase j, d i r)) :
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, paths G f i) ≤ ∑ i, (1 + ∑ j, d i j) := by
  simpa using split_order_weighted G d (fun _ => 1) hsplit

#print axioms split_order_weighted
#print axioms split_order
end Replication.GraphMargin
