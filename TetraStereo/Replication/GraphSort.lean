import TetraStereo.Replication.GraphOrder

/-!
# Extracting a vertex order from a pure graph form

An interaction with zero reverse loss has forward loss exactly q.
Every edge therefore increases the positive fixed point strictly.
Ranking its entries with arbitrary tie breaking recovers the orientation.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem Pattern.zero_reverse {q : ℕ} {l : ℝ} (h : Pattern q l 0) : l = q := by
  obtain ⟨s,hl,hk⟩ := h
  have hc : s.c = 0 := by simpa using hk.symm
  have ⟨ha,hd⟩ : s.a = 1 ∧ s.d = 1 := by simpa [hc] using s.det
  have left := s.left
  have outside := s.outside
  simp only [budget, one_mul, ha, hc, hd] at left outside
  have hb : s.b = q := by omega
  simpa [ha,hb] using hl

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x : I → ℝ}

/-- Break ties in a finite sequence while preserving every strict comparison. -/
private theorem rank_entries (x : I → ℝ) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i j, x i < x j → f i < f j := by
  let e := Fintype.equivFin I
  let S := fun i => univ.filter fun j => x j < x i
  let f := fun i => (S i).card * Fintype.card I + (e i).val
  have ordered_lt (i j : I) (h : x i < x j) : f i < f j := by
    have sub : S i ⊆ S j := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hk).2 h⟩
    have small : (S i).card < (S j).card := by
      apply card_lt_card
      exact (ssubset_iff_of_subset sub).mpr
        ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩,fun hi => lt_irrefl _ (mem_filter.mp hi).2⟩
    have cmp := Nat.mul_le_mul_right (Fintype.card I) small
    rw [Nat.succ_mul] at cmp
    unfold f
    have lim := (e i).isLt
    omega
  refine ⟨f,?_,ordered_lt⟩
  intro i j he
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · exact ((ordered_lt i j h).ne he).elim
  · have same : S i = S j := by simp only [S, h]
    unfold f at he
    rw [same] at he
    exact e.injective (Fin.ext (Nat.add_left_cancel he))
  · exact ((ordered_lt j i h).ne he.symm).elim

/-- In a pure feasible form each nonzero incoming loss comes from a
strictly earlier vertex in the order of the fixed point. -/
theorem sort_pure (h : Form G L) (hx : 0 ≤ x) (he : step L x = x)
    (hp : ∀ i j, ¬ Mixed L i j) :
    ∃ f : I → ℕ, Function.Injective f ∧ L = ordered G f := by
  obtain ⟨f,hf,rank⟩ := rank_entries x
  have back (i j : I) (hij : f i ≤ f j) : L i j = 0 := by
    refine le_antisymm (le_of_not_gt fun hl => ?_) (h.2 i j).cell.nn
    have z : L j i = 0 :=
      le_antisymm (le_of_not_gt fun hk => hp i j ⟨hl,hk⟩) (h.2 j i).cell.nn
    have eq := Pattern.zero_reverse (z ▸ h.2 i j)
    have natpos : 0 < G.q i j := by rw [eq] at hl; exact_mod_cast hl
    have one : 1 ≤ L i j := by rw [eq]; exact_mod_cast (show 1 ≤ G.q i j from natpos)
    have single := single_le_sum (s := univ) (f := fun k => L i k * x k)
      (fun k _ => mul_nonneg (h.2 i k).cell.nn (hx k)) (mem_univ j)
    apply hij.not_gt
    apply rank
    have row := congrFun he i
    unfold step at row
    linarith [le_mul_of_one_le_left (hx j) one]
  refine ⟨f,hf,?_⟩
  funext i j
  unfold ordered
  split
  · rename_i e
    exact Pattern.zero_reverse (back j i e.le ▸ h.2 i j)
  · rename_i e
    exact back i j (le_of_not_gt e)

#print axioms Pattern.zero_reverse
#print axioms sort_pure
end Replication.GraphMargin
