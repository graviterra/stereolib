import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Graviterra — invariant minimizers in complete rank lattices

A continuous submodular objective need not live on a compact lattice.
Summable errors give a minimizer by tail joins. Strict rank then gives
a largest minimizer, fixed by every symmetry of the optimization problem.
This is the selection step in the restricted independent-list estimate.
-/

noncomputable section
namespace Graviterra.Primary.Minimum
open Filter Topology

variable {L : Type*} [CompleteLattice L]

/-- Only sequential continuity on the two kinds of chains is needed. -/
structure ContinuousOrder (F : L → ℝ) : Prop where
  up : ∀ u : ℕ → L, Monotone u →
    Tendsto (fun n => F (u n)) atTop (𝓝 (F (⨆ n, u n)))
  down : ∀ u : ℕ → L, Antitone u →
    Tendsto (fun n => F (u n)) atTop (𝓝 (F (⨅ n, u n)))

private def merge (u : ℕ → L) (i : ℕ) : ℕ → L
  | 0 => u i
  | j+1 => merge u i j ⊔ u (i+j+1)

private def tail (u : ℕ → L) (i : ℕ) := ⨆ j, merge u i j

private theorem merge_mono (u : ℕ → L) (i : ℕ) : Monotone (merge u i) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem le_tail (u : ℕ → L) {i k : ℕ} (h : i ≤ k) : u k ≤ tail u i := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  refine le_iSup_of_le l ?_
  cases l with
  | zero => exact le_rfl
  | succ l => exact le_sup_right

private theorem tail_anti (u : ℕ → L) : Antitone (tail u) := by
  intro i k h
  apply iSup_le
  intro j
  induction j with
  | zero => exact le_tail u h
  | succ j ih => exact sup_le ih (le_tail u (by omega))

private def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private theorem eps_strict (n : ℕ) : eps (n+1) < eps n := by
  unfold eps
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  rw [Nat.cast_succ]
  linarith

private theorem eps_zero : Tendsto eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem attained (F : L → ℝ) (hb : BddBelow (Set.range F))
    (hc : ContinuousOrder F)
    (hs : ∀ x y, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y) :
    ∃ z, ∀ x, F z ≤ F x := by
  let m := sInf (Set.range F)
  have hl (x : L) : m ≤ F x := csInf_le hb ⟨x, rfl⟩
  have approx (i : ℕ) : ∃ x, F x < m + (eps i - eps (i+1)) := by
    have h : m < m + (eps i - eps (i+1)) := by linarith [eps_strict i]
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty F) h
    exact ⟨x, hx⟩
  choose u hu using approx
  have bound (i j : ℕ) :
      F (merge u i j) ≤ m + eps i - eps (i+j+1) := by
    induction j with
    | zero =>
      change F (u i) ≤ m + eps i - eps (i+1)
      linarith [hu i]
    | succ j ih =>
      rw [merge]
      have h := hs (merge u i j) (u (i+j+1))
      have t := hl (merge u i j ⊓ u (i+j+1))
      rw [show i+(j+1)+1 = i+j+1+1 by omega]
      linarith [hu (i+j+1)]
  have ub (i : ℕ) : F (tail u i) ≤ m + eps i := by
    apply le_of_tendsto (hc.up _ (merge_mono u i))
    exact Eventually.of_forall fun j => (bound i j).trans
      (sub_le_self _ (eps_pos _).le)
  have lim := eps_zero.const_add m
  rw [add_zero] at lim
  have h := le_of_tendsto_of_tendsto (hc.down _ (tail_anti u)) lim
    (Eventually.of_forall ub)
  exact ⟨_, fun x => h.trans (hl x)⟩

theorem greatest (F r : L → ℝ) (hr : StrictMono r)
    (hb : BddBelow (Set.range F)) (hc : ContinuousOrder F)
    (hs : ∀ x y, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y) :
    ∃ z, (∀ x, F z ≤ F x) ∧ ∀ x, F x ≤ F z → x ≤ z := by
  obtain ⟨z, hz⟩ := attained F hb hc hs
  let S := {x | F x = F z}
  have sup_closed (x y : L) (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S := by
    change F x = F z at hx
    change F y = F z at hy
    change F (x ⊔ y) = F z
    linarith [hs x y, hz (x ⊓ y), hz (x ⊔ y)]
  let M := sSup (r '' S)
  have hbdd : BddAbove (r '' S) := by
    exact ⟨r ⊤, by rintro _ ⟨x, _, rfl⟩; exact hr.monotone le_top⟩
  have approx (i : ℕ) : ∃ x ∈ S, M - eps i < r x := by
    have hn : (r '' S).Nonempty := ⟨r z, z, rfl, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hn (sub_lt_self M (eps_pos i))
    exact ⟨x,hx,ht⟩
  choose u hu ha using approx
  let m := tail u 0
  have hin : F m = F z := by
    have hj (j : ℕ) : merge u 0 j ∈ S := by
      induction j with
      | zero => exact hu 0
      | succ j ih => exact sup_closed _ _ ih (hu _)
    exact tendsto_nhds_unique (hc.up _ (merge_mono u 0))
      (tendsto_const_nhds.congr fun j => Eq.symm (show F (merge u 0 j) = F z from hj j))
  have hrm : M ≤ r m := by
    have t := (tendsto_const_nhds (x := M)).sub eps_zero
    rw [sub_zero] at t
    exact le_of_tendsto t (Eventually.of_forall fun j =>
      (ha j).le.trans (hr.monotone (le_tail u (Nat.zero_le j))))
  refine ⟨m, fun x => hin.trans_le (hz x), ?_⟩
  intro x hx
  have hxs : x ∈ S := le_antisymm (hx.trans_eq hin) (hz x)
  have hxm : r (x ⊔ m) ≤ M := le_csSup hbdd ⟨_, sup_closed x m hxs hin, rfl⟩
  by_contra hne
  have hlt : m < x ⊔ m := lt_of_le_not_ge le_sup_right (fun h => hne (le_sup_left.trans h))
  exact (hr hlt).not_ge (hxm.trans hrm)

/-- Transfer a nonnegativity test from fixed labels to all labels. -/
theorem invariant_test {ι : Type*} (G : ι → L ≃o L) (F r : L → ℝ)
    (hr : StrictMono r) (hb : BddBelow (Set.range F)) (hc : ContinuousOrder F)
    (hs : ∀ x y, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y)
    (pres : ∀ i x, F (G i x) = F x)
    (check : ∀ x, (∀ i, G i x = x) → 0 ≤ F x) :
    ∀ x, 0 ≤ F x := by
  obtain ⟨z, hz, hmax⟩ := greatest F r hr hb hc hs
  have hfix (i : ι) : G i z = z := by
    have e := pres i ((G i).symm z)
    rw [OrderIso.apply_symm_apply] at e
    refine le_antisymm (hmax _ (pres i _).le) ?_
    simpa using (G i).monotone (hmax _ e.ge)
  exact fun x => (check z hfix).trans (hz x)

end Graviterra.Primary.Minimum

#print axioms Graviterra.Primary.Minimum.attained
#print axioms Graviterra.Primary.Minimum.greatest
#print axioms Graviterra.Primary.Minimum.invariant_test
