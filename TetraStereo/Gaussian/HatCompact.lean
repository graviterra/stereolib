import TetraStereo.Gaussian.HatLabel
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Graviterra — literal intersections and compactness for arithmetic hats

A diagonal choice at the finite stages handles a sequence of demands.
Rank then transfers the result to families of any size, without assuming
saturation of the ultrafilter or complementability of the arithmetic labels.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

variable {S : System} {I J : Type}

def tol (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma tol_zero : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma tol_pos (j : ℕ) : 0 < tol j := Nat.one_div_pos_of_nat

theorem diagonal (S : System) {p : ℕ → ℕ → Prop}
    (hp : ∀ j, ∀ᶠ n in along S, p j n) :
    ∃ k : ℕ → ℕ, Tendsto k (along S) atTop ∧ ∀ᶠ n in along S, p (k n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun j => p j n) n, tendsto_atTop.2 ?_, ?_⟩
  · intro j
    exact ((hp j).and ((eventually_ge_atTop j).filter_mono S.cofinal)).mono
      (fun _ h => Nat.le_findGreatest h.2 h.1)
  exact (hp 0).mono fun n h => Nat.findGreatest_spec (P := fun j => p j n) (Nat.zero_le n) h

variable [Fintype I]

/-- Change the representative at a negligible cost, then squeeze by defects. -/
theorem approx_mem (Q : Label S I) (x : I → Space S)
    (h : ∀ ε : ℝ, 0 < ε → ∃ P : Label S I, dim P - dim (P ⊓ Q) < ε ∧
      ∃ y ∈ hat P, x-y ∈ hat Q) : x ∈ hat Q := by
  obtain ⟨f,rfl⟩ := vector_onto S I x
  apply (mem_hat Q f).mpr
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (size_nonneg _ _),?_⟩
  intro ε hε
  obtain ⟨P,hP,_,⟨g,hg,rfl⟩,hx⟩ := h ε hε
  rw [← map_sub, mem_hat] at hx
  have ht := Tendsto.add hx ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q)))
  rw [zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hP)] with n hn
  refine lt_of_le_of_lt ?_ hn
  have pair : cost S (residue Q f) n ≤ cost S (residue Q (f-g)) n + cost S (residue Q g) n := by
    apply size_pair
    intro a b ha hb
    have he (w) : residue Q f n w = residue Q (f-g) n w + residue Q g n w := by
      change QuotientAddGroup.mk' (Q n) (f n w) =
        QuotientAddGroup.mk' (Q n) (f n w - g n w) + QuotientAddGroup.mk' (Q n) (g n w)
      rw [map_sub, sub_add_cancel]
    rw [he a,he b,ha,hb]
  exact pair.trans (add_le_add le_rfl (cost_upper Q n (hg n)))

lemma hat_finite (P : J → Label S I) (s : Finset J) :
    hat (s.inf P) = {x | ∀ i ∈ s, x ∈ hat (P i)} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hat_top]
  | insert i s _ ih => rw [Finset.inf_insert, hat_inf, ih]; ext; simp

lemma near_inf (P : J → Label S I) :
    ∃ b : ℝ, ∃ s : ℕ → Finset J, Monotone s ∧
      (∀ t : Finset J, b ≤ dim (t.inf P)) ∧
      (∀ j, dim ((s j).inf P) < b + tol j) ∧
      (∀ a : ℝ, (∀ t : Finset J, a ≤ dim (t.inf P)) → a ≤ b) := by
  classical
  let f := fun t : Finset J => dim (t.inf P)
  let b := ⨅ t, f t
  have hb : BddBelow (range f) := ⟨0,by rintro _ ⟨_,rfl⟩; exact dim_nonneg _⟩
  choose t ht using fun j => exists_lt_of_ciInf_lt (f := f)
    (show b < b + tol j from lt_add_of_pos_right b (tol_pos j))
  let s := fun j => (Finset.range (j+1)).biUnion t
  refine ⟨b,s,?_,fun t => ciInf_le hb t,?_,fun a ha => le_ciInf ha⟩
  · intro i j hij x hx
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨k, Finset.range_mono (Nat.add_le_add_right hij 1) hk,hx⟩
  intro j
  refine lt_of_le_of_lt (dim_mono ?_) (ht j)
  exact Finset.le_inf fun i hi => Finset.inf_le
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_self j),hi⟩)

lemma hat_mono_eventually {P Q : Label S I}
    (h : ∀ᶠ n in along S, P n ≤ Q n) : hat P ⊆ hat Q := by
  rw [hat_subset]
  exact tendsto_nhds_unique (dim_tendsto P)
    ((dim_tendsto (P ⊓ Q)).congr' (h.mono fun n hn => by
      change size _ ↥(P n ⊓ Q n) = _
      rw [inf_eq_left.mpr hn]
      rfl))


/-- Literal intersection, with its dimension equal to the infimum of
the dimensions of the finite subintersections. -/
theorem all_meets (P : J → Label S I) :
    ∃ L : Label S I, hat L = {x | ∀ i, x ∈ hat (P i)} ∧
      ∀ a : ℝ, (∀ t : Finset J, a ≤ dim (t.inf P)) → a ≤ dim L := by
  classical
  obtain ⟨b,s,hs,hb,ht,hmax⟩ := near_inf P
  let D := fun j => (s j).inf P
  have good (j) : ∀ᶠ n in along S, b - tol j ≤ stage (D j) n :=
    ((dim_tendsto (D j)).eventually (lt_mem_nhds
      ((sub_lt_self b (tol_pos j)).trans_le (hb (s j))))).mono fun _ h => le_of_lt h
  obtain ⟨k,hk,hgood⟩ := diagonal S good
  let L : Label S I := fun n => D (k n) n
  have hlow : b ≤ dim L := by
    have hle := le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := b) |>.sub (tol_zero.comp hk)) (dim_tendsto L) hgood
    rwa [sub_zero] at hle
  have below (j) : hat L ⊆ hat (D j) := by
    apply hat_mono_eventually
    filter_upwards [hk.eventually (eventually_ge_atTop j)] with n hn
    exact (show D (k n) ≤ D j from Finset.le_inf fun i hi => Finset.inf_le (hs hn hi)) n
  refine ⟨L,?_,fun a ha => (hmax a ha).trans hlow⟩
  ext x
  change x ∈ hat L ↔ ∀ i, x ∈ hat (P i)
  constructor
  · intro hx i
    apply approx_mem
    intro ε hε
    obtain ⟨j,hj⟩ := (tol_zero.eventually (gt_mem_nhds hε)).exists
    have hor := hb (insert i (s j))
    rw [Finset.inf_insert,inf_comm] at hor
    refine ⟨D j,?_,x,below j hx,by rw [sub_self]; exact hat_zero _⟩
    change dim ((s j).inf P) - _ < ε
    exact sub_lt_iff_lt_add'.mpr ((ht j).trans_le (add_le_add hor (le_of_lt hj)))
  intro hx
  apply approx_mem
  intro ε hε
  obtain ⟨j,hj⟩ := (tol_zero.eventually (gt_mem_nhds hε)).exists
  have hdim := (hat_subset _ _).mp (below j)
  refine ⟨D j,?_,x,?_,by rw [sub_self]; exact hat_zero _⟩
  · rw [inf_comm,← hdim]
    exact sub_lt_iff_lt_add'.mpr ((ht j).trans_le (add_le_add hlow (le_of_lt hj)))
  rw [show D j = (s j).inf P from rfl,hat_finite]
  exact fun i _ => hx i

/-- Every family of translated hats in a fixed finite arity having the finite
intersection property is simultaneously solvable on the function quotient. -/
theorem compact_cosets (P : J → Label S I) (x : J → I → Space S)
    (h : ∀ t : Finset J, ∃ y, ∀ i ∈ t, y - x i ∈ hat (P i)) :
    ∃ y, ∀ i, y - x i ∈ hat (P i) := by
  classical
  obtain ⟨b,s,hs,hb,ht,_⟩ := near_inf P
  choose z hz using fun j => h (s j)
  choose f hf using fun j => vector_onto S I (z j)
  choose g hg using fun i => vector_onto S I (x i)
  have good (j) : ∀ᶠ n in along S, ∀ i ∈ s j, cost S (residue (P i) (f j - g i)) n < tol j := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hm : Tiny S (residue (P i) (f j - g i)) := by
      rw [← mem_hat,map_sub,hf,hg]
      exact hz j i hi
    exact Tendsto.eventually hm (gt_mem_nhds (tol_pos j))
  obtain ⟨k,hk,hgood⟩ := diagonal S good
  let a : Bundle S I := fun n => f (k n) n
  let y := vector S I a
  have each (j) (i) (hi : i ∈ s j) : y - x i ∈ hat (P i) := by
    rw [← hg i,show y = vector S I a from rfl,← map_sub,mem_hat]
    apply tendsto_order.mpr
    refine ⟨fun u hu => Eventually.of_forall fun _ => hu.trans_le (size_nonneg _ _),?_⟩
    intro ε hε
    filter_upwards [hk.eventually (eventually_ge_atTop j),hgood,
      (tol_zero.comp hk).eventually (gt_mem_nhds hε)] with n hn hg' htol
    exact lt_trans (hg' i (hs hn hi)) htol
  refine ⟨y,fun i => approx_mem _ _ ?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := (tol_zero.eventually (gt_mem_nhds hε)).exists
  obtain ⟨w,hw⟩ := h (insert i (s j))
  have hor := hb (insert i (s j))
  rw [Finset.inf_insert,inf_comm] at hor
  refine ⟨(s j).inf P, sub_lt_iff_lt_add'.mpr ((ht j).trans_le
    (add_le_add hor (le_of_lt hj))), y - w, ?_, ?_⟩
  · rw [hat_finite]
    intro l hl
    have hd := hat_sub (P l) (each j l hl) (hw l (Finset.mem_insert_of_mem hl))
    rwa [sub_sub_sub_cancel_right] at hd
  rw [sub_sub_sub_cancel_left]
  exact hw i (Finset.mem_insert_self ..)

#print axioms approx_mem
#print axioms diagonal
#print axioms all_meets
#print axioms compact_cosets

end Graviterra.Hat
