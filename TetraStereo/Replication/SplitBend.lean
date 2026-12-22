import TetraStereo.Replication.GraphOrder

/-!
# An order with one path of length two

Place a degree-two vertex between the two color classes of its deletion.
If its neighbors have opposite colors, the only path with at least two
edges passes through this vertex. Its weight is the product of the two
incident weights.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
variable {I : Type*} [Fintype I]

private theorem bend_rank (m : I) (c : I → Bool) :
    ∃ f : I → ℕ, Function.Injective f ∧
      (∀ i, f i < f m ↔ i ≠ m ∧ c i = false) ∧
      (∀ i, f m < f i ↔ i ≠ m ∧ c i = true) := by
  let n := Fintype.card I
  let e := Fintype.equivFin I
  let f := fun i => (if i = m then n else if c i then 2*n else 0) + (e i).val
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    apply e.injective
    apply Fin.ext
    have hi : (e i).val < n := (e i).isLt
    have hj : (e j).val < n := (e j).isLt
    unfold f at h
    split_ifs at h <;> omega
  have h : (e m).val < n := (e m).isLt
  constructor <;> intro i <;> have hi : (e i).val < n := (e i).isLt
  all_goals
    by_cases eq : i = m
    · simp [eq]
    · cases hc : c i <;> simp [f,eq,hc] <;> omega

private theorem bend_edges (G : Graph I) (f : I → ℕ) (hf : Function.Injective f) :
    2 * (∑ i, ∑ j, if f j < f i then G.q i j else 0) = ∑ i, ∑ j, G.q i j := by
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (f j) (f i) with h|h|h
  · simp [h,not_lt.mpr h.le]
  · obtain rfl := hf h
    simp [G.diag]
  · simp [h,not_lt.mpr h.le,G.symm j i]

/-- The extra term counts the choices of edge labels on a → m → b. -/
theorem splitBend (G : Graph I) (m a b : I) (c : I → Bool)
    (hm : ∀ j, 0 < G.q m j ↔ j = a ∨ j = b)
    (hc : ∀ i j, i ≠ m → j ≠ m → 0 < G.q i j → c i ≠ c j)
    (ha : c a = false) (hb : c b = true) :
    ∃ f : I → ℕ, Function.Injective f ∧
      2 * (∑ i, paths G f i) = 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
        2 * (G.q m a * G.q m b) := by
  obtain ⟨f,hf,low,high⟩ := bend_rank m c
  have am : f a < f m := (low a).mpr ⟨fun h =>
    ((hm a).mpr (.inl rfl)).ne' (by rw [h,G.diag]), ha⟩
  have mb : f m < f b := (high b).mpr ⟨fun h =>
    ((hm b).mpr (.inr rfl)).ne' (by rw [h,G.diag]), hb⟩
  have source (i : I) (hi : f i < f m) : paths G f i = 1 := by
    rw [paths,add_eq_left]
    apply sum_eq_zero
    intro j _
    split
    · rename_i h
      obtain ⟨ni,ci⟩ := (low i).mp hi
      obtain ⟨nj,cj⟩ := (low j).mp (h.trans hi)
      have z := Nat.eq_zero_of_not_pos (fun p => hc i j ni nj p (ci.trans cj.symm))
      rw [z,zero_mul]
    · rfl
  have mid : paths G f m = 1 + G.q m a := by
    rw [paths,sum_eq_single a]
    · rw [dif_pos am,source a am,mul_one]
    · intro j _ ne
      by_cases p : 0 < G.q m j
      · obtain rfl := ((hm j).mp p).resolve_left ne
        rw [dif_neg mb.not_gt]
      · simp [Nat.eq_zero_of_not_pos p]
    · simp
  have contribution (i j : I) :
      (if _h : f j < f i then G.q i j * paths G f j else 0) =
        (if f j < f i then G.q i j else 0) +
        (if j = m then if i = b then G.q m a * G.q m b else 0 else 0) := by
    by_cases jm : j = m
    · subst j
      by_cases ib : i = b
      · subst i
        simp [mb,mid,G.symm b m]
        ring
      by_cases p : 0 < G.q m i
      · obtain rfl := ((hm i).mp p).resolve_right ib
        simp [am.not_gt,ib]
      · simp [ib,G.symm i m,Nat.eq_zero_of_not_pos p]
    by_cases lt : f j < f i
    · by_cases p : 0 < G.q i j
      · have early : f j < f m := by
          rcases lt_or_gt_of_ne (hf.ne jm) with h | h
          · exact h
          obtain ⟨ni,ci⟩ := (high i).mp (h.trans lt)
          exact (hc i j ni jm p (ci.trans ((high j).mp h).2.symm)).elim
        simp [lt,source j early,jm]
      · simp [jm,Nat.eq_zero_of_not_pos p]
    · simp [jm,lt]
  have count (i : I) : paths G f i = 1 + (∑ j, if f j < f i then G.q i j else 0) +
      if i = b then G.q m a * G.q m b else 0 := by
    rw [paths]
    simp only [contribution,sum_add_distrib,add_assoc]
    simp
  refine ⟨f,hf,?_⟩
  simp only [count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    Nat.mul_add,bend_edges G f hf]
  simp

#print axioms splitBend
end Replication.GraphMargin
