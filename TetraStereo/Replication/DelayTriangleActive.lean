import TetraStereo.Replication.DelayTriangleRow

/-!
# Simultaneous activation for arbitrary weighted graphs

An edge with two spare positions admits another step. At a state
maximizing the total charges one endpoint of every edge is exhausted.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
variable {I W : Type*} [Fintype I] [Fintype W]

namespace Activation

private structure State (q : I → I → ℕ) (g : I → W → ℝ) (c : I → I → ℕ)
    (E : I → I → Finset W) : Prop where
  row : ∀ i, Row g i (c i) (E i)
  edge : ∀ i j, (E j i).card ≤ c i j + c j i ∧
    q i j * (E j i).card ≤ (q i j + 1) * c i j + c j i

private theorem maximal (q : I → I → ℕ) (g : I → W → ℝ)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) (win : ∀ i, 0 < ∑ w, g i w) :
    ∃ c E, State q g c E ∧
      ∀ d F, State q g d F → (∑ i, ∑ j, d i j) ≤ ∑ i, ∑ j, c i j := by
  classical
  let f := (range (Fintype.card W + 1)).filter (fun n =>
    ∃ c E, State q g c E ∧ (∑ i, ∑ j, c i j) = n)
  have he : f.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),
      fun _ _ => 0, fun _ _ => ∅, ⟨Row.initial g,by simp⟩,by simp⟩⟩
  obtain ⟨n,hn,m⟩ := exists_max_image f id he
  obtain ⟨c,E,h,rfl⟩ := (mem_filter.mp hn).2
  refine ⟨c,E,h,fun d F hd => ?_⟩
  apply m (∑ i, ∑ j, d i j)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),d,F,hd,rfl⟩
  apply le_trans _ (partition single)
  exact sum_le_sum fun i _ => (Nat.le_add_left _ _).trans ((hd.row i).room (win i) single)

private theorem charge {a b u q r c d : ℕ}
    (edge : r ≤ c+d ∧ q*r ≤ (q+1)*c+d) (cost : a+b = q) (hu : u ≤ q) (cu : u ≤ a+1) :
    r+u ≤ c+a+(d+b) ∧ q*(r+u) ≤ (q+1)*(c+a)+(d+b) := by
  have mul := Nat.mul_le_mul_left q cu
  simp only [Nat.mul_add, Nat.mul_one,Nat.add_mul, Nat.one_mul] at *
  omega

private theorem grow {q : I → I → ℕ} {g : I → W → ℝ} {c : I → I → ℕ}
    {E : I → I → Finset W} {i j : I}
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k)
    (win : ∀ i, 0 < ∑ w, g i w)
    (block : ∀ i k, i ≠ k → ∀ s : Finset W, s.card ≤ q i k + 1 →
      (∑ w ∈ s, g i w) ≤ 0 ∨ (∑ w ∈ s, g k w) ≤ 0)
    (symm : ∀ i j, q i j = q j i) (h : State q g c E)
    (ne : i ≠ j) (hq : 0 < q i j) (mi : (E j i).card ≤ ∑ k, c i k)
    (mj : (E i j).card ≤ ∑ k, c j k) :
    ∃ d F, State q g d F ∧ (∑ i, ∑ j, c i j) < ∑ i, ∑ j, d i j := by
  classical
  have neg {i j : I} (ne : i ≠ j) (w : W) (hw : w ∈ wins g i \ E j i) : g j w ≤ 0 :=
    le_of_not_gt fun a => ne (single i j w (wins_mem.mp (mem_sdiff.mp hw).1) a)
  have block' (U : Finset W) (hu : U ⊆ wins g i \ E j i)
      (V : Finset W) (hv : V ⊆ wins g j \ E i j) (l : U.card + V.card ≤ q i j+1) :
      (∑ w ∈ U, g i w) + (∑ w ∈ V, g i w) ≤ 0 ∨
      (∑ w ∈ V, g j w) + (∑ w ∈ U, g j w) ≤ 0 := by
    have dis : Disjoint U V := disjoint_left.mpr fun w hx hy =>
      (neg ne _ (hu hx)).not_gt (wins_mem.mp (mem_sdiff.mp (hv hy)).1)
    have z := block i j ne (U ∪ V) ((card_union_le _ _).trans l)
    rw [sum_union dis,sum_union dis,add_comm (∑ w ∈ U, g j w)] at z
    exact z
  obtain ⟨U,hu,V,hv,a,b,ab,lu,lv,cu,cv,pu,pv⟩ :=
    pair_step _ _ _ _ _ hq (neg ne) (neg ne.symm)
      ((h.row i).free (win i) single ((h.row j).sub i) mi ne)
      ((h.row j).free (win j) single ((h.row i).sub j) mj ne.symm) block'
  let d := fun k l => if k = i ∧ l = j then c i j + a else
    if k = j ∧ l = i then c j i + b else c k l
  let F := fun k l => if k = i ∧ l = j then E i j ∪ V else
    if k = j ∧ l = i then E j i ∪ U else E k l
  have dj : Disjoint (E i j) V :=
    disjoint_left.mpr fun w hw m => (mem_sdiff.mp (hv m)).2 hw
  have di : Disjoint (E j i) U :=
    disjoint_left.mpr fun w hw m => (mem_sdiff.mp (hu m)).2 hw
  have valid : State q g d F := by
    constructor
    · intro k
      by_cases e : k = i
      · subst k
        have dc : d i = Function.update (c i) j (c i j + a) := by
          ext l; by_cases el : l = j
          · subst l; simp [d]
          · simp [d,ne,el]
        have ef : F i = Function.update (E i) j (E i j ∪ V) := by
          funext l; by_cases el : l = j
          · subst l; simp [F]
          · simp [F,ne,el]
        rw [dc,ef]
        exact (h.row i).add ne mi hv pu
      by_cases t : k = j
      · subst k
        have dc : d j = Function.update (c j) i (c j i + b) := by
          ext l; by_cases el : l = i
          · subst l; simp [d,ne.symm]
          · simp [d,ne.symm,el]
        have ef : F j = Function.update (E j) i (E j i ∪ U) := by
          funext l; by_cases el : l = i
          · subst l; simp [F,ne.symm]
          · simp [F,ne.symm,el]
        rw [dc,ef]
        exact (h.row j).add ne.symm mj hu pv
      simpa [d,F,e,t] using h.row k
    · intro k l
      by_cases e : k = i ∧ l = j
      · obtain ⟨rfl,rfl⟩ := e
        simp only [F,d,ne,ne.symm,and_self,if_true,
          if_false,card_union_of_disjoint di]
        exact charge (h.edge _ _) ab lu cu
      by_cases t : k = j ∧ l = i
      · obtain ⟨rfl,rfl⟩ := t
        simp only [F,d,ne,ne.symm,and_self,if_true,
          if_false,card_union_of_disjoint dj]
        exact charge (h.edge _ _) (by rw [add_comm b,ab,symm]) (by rwa [symm]) cv
      have e' : ¬(l = j ∧ k = i) := fun a => e a.symm
      have t' : ¬(l = i ∧ k = j) := fun a => t a.symm
      simpa only [d,F,if_neg e,if_neg t,if_neg e',if_neg t'] using h.edge k l
  have inc (k l) : c k l ≤ d k l := by
    unfold d
    split_ifs with h1 h2
    · obtain ⟨rfl,rfl⟩ := h1
      omega
    · obtain ⟨rfl,rfl⟩ := h2
      omega
    · exact le_rfl
  refine ⟨d,F,valid,sum_lt_sum (fun k _ => sum_le_sum fun l _ => inc k l) ?_⟩
  by_cases ha : 0 < a
  · exact ⟨i,mem_univ _,sum_lt_sum (fun l _ => inc i l) ⟨j,mem_univ _,by simp [d,ha]⟩⟩
  · have hb : 0 < b := by omega
    exact ⟨j,mem_univ _,sum_lt_sum (fun l _ => inc j l) ⟨i,mem_univ _,by simp [d,ne.symm,hb]⟩⟩

end Activation

open Activation

/-- Simultaneous edge bounds with each row's actual position budget. -/
theorem activation_rows (q : I → I → ℕ) (diag : ∀ i, q i i = 0)
    (symm : ∀ i j, q i j = q j i) (g : I → W → ℝ)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) (win : ∀ i, 0 < ∑ w, g i w)
    (block : ∀ i k, i ≠ k → ∀ s : Finset W, s.card ≤ q i k + 1 →
      (∑ w ∈ s, g i w) ≤ 0 ∨ (∑ w ∈ s, g k w) ≤ 0) :
    ∃ c : I → I → ℕ, (∀ i, c i i = 0) ∧
      (∀ i, 1 + (∑ j, c i j) ≤ (univ.filter fun w => 0 < g i w).card) ∧
      ∀ i j, 0 < q i j →
        (1 + (∑ k, c i k) ≤ c i j + c j i ∧
          q i j * (1 + ∑ k, c i k) ≤ (q i j + 1) * c i j + c j i) ∨
        (1 + (∑ k, c j k) ≤ c j i + c i j ∧
          q i j * (1 + ∑ k, c j k) ≤ (q i j + 1) * c j i + c i j) := by
  obtain ⟨c,E,h,maximality⟩ := maximal q g single win
  refine ⟨c,fun i => (h.row i).diag,fun i => (h.row i).room (win i) single,?_⟩
  intro i j hq
  have ne : i ≠ j := by rintro rfl; rw [diag] at hq; omega
  by_cases mi : (E j i).card ≤ ∑ k, c i k
  · by_cases mj : (E i j).card ≤ ∑ k, c j k
    · obtain ⟨d,F,valid,lt⟩ := grow single win block symm h ne hq mi mj
      exact (lt.not_ge (maximality d F valid)).elim
    · right
      rw [symm i j]
      have le : 1 + (∑ k, c j k) ≤ (E i j).card := by omega
      exact ⟨le.trans (h.edge j i).1,(Nat.mul_le_mul_left _ le).trans (h.edge j i).2⟩
  · left
    have le : 1 + (∑ k, c i k) ≤ (E j i).card := by omega
    exact ⟨le.trans (h.edge i j).1,(Nat.mul_le_mul_left _ le).trans (h.edge i j).2⟩

/-- Summed form of the weighted activation certificate. -/
theorem activation (q : I → I → ℕ) (diag : ∀ i, q i i = 0)
    (symm : ∀ i j, q i j = q j i) (g : I → W → ℝ)
    (single : ∀ i k w, 0 < g i w → 0 < g k w → i = k) (win : ∀ i, 0 < ∑ w, g i w)
    (block : ∀ i k, i ≠ k → ∀ s : Finset W, s.card ≤ q i k + 1 →
      (∑ w ∈ s, g i w) ≤ 0 ∨ (∑ w ∈ s, g k w) ≤ 0) :
    ∃ c : I → I → ℕ, (∀ i, c i i = 0) ∧
      (∑ i, (1 + ∑ j, c i j)) ≤ Fintype.card W ∧
      ∀ i j, 0 < q i j →
        (1 + (∑ k, c i k) ≤ c i j + c j i ∧
          q i j * (1 + ∑ k, c i k) ≤ (q i j + 1) * c i j + c j i) ∨
        (1 + (∑ k, c j k) ≤ c j i + c i j ∧
          q i j * (1 + ∑ k, c j k) ≤ (q i j + 1) * c j i + c i j) := by
  obtain ⟨c,e,b,r⟩ := activation_rows q diag symm g single win block
  exact ⟨c,e,(sum_le_sum (fun i _ => b i)).trans (partition single),r⟩

#print axioms activation_rows
#print axioms activation
end Replication.GraphMargin
