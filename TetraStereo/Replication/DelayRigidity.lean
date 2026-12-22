import TetraStereo.Replication.DelayPrefix
import TetraStereo.Replication.DelayPositions
import TetraStereo.Replication.GraphOptimum

/-!
# Equality in the vertex-and-edge lower bound

Take the smallest possible increase in each response length when one
opponent is added. The pair inequality pays for the entire edge weight
using the two minima. Equality in the total count makes all increases
constant. Two consecutive positive increases on distinct edges would
then give strict slack in the pair inequality. Orienting the edges
toward a positive increase therefore gives a bipartition.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

universe u v
variable {I : Type u} [Fintype I]

private theorem color_increases (G : Graph I) (m : I → I → ℕ)
    (pair : ∀ i j, G.q i j = m i j + m j i)
    (stop : ∀ i j k, i ≠ k → 0 < m i j → 0 < m j k → False) :
    ∃ b : I → Bool, ∀ i j, b i = b j → G.q i j = 0 := by
  let f := Fintype.equivFin I
  let A := fun i j => 0 < m i j ∧ (m j i = 0 ∨ f i < f j)
  let b := fun i => decide (∃ j, A i j)
  have step (i j) (a : A i j) : b i ≠ b j := by
    have out : ¬ ∃ k, A j k := by
      rintro ⟨k,c⟩
      by_cases e : i = k
      · subst k
        exact (a.2.resolve_left c.1.ne').not_ge (c.2.resolve_left a.1.ne').le
      exact stop i j k e a.1 c.1
    simp [b,show ∃ j, A i j from ⟨j,a⟩,out]
  refine ⟨b,fun i j eq => ?_⟩
  by_contra h
  have p : 0 < m i j + m j i := (pair i j) ▸ Nat.pos_of_ne_zero h
  rcases lt_trichotomy (f i) (f j) with hlt | he | hgt
  · by_cases u : 0 < m i j
    · exact step i j ⟨u,Or.inr hlt⟩ eq
    exact step j i ⟨by omega,Or.inl (by omega)⟩ eq.symm
  · obtain rfl := f.injective he
    exact h (G.diag i)
  · by_cases u : 0 < m j i
    · exact step j i ⟨u,Or.inr hgt⟩ eq.symm
    exact step i j ⟨by omega,Or.inl (by omega)⟩ eq

omit [Fintype I] in
private theorem response_sum (F : Finset I → ℕ) (m : I → ℕ)
    (mono : Monotone F) (lo : ∀ j S, j ∉ S → m j ≤ F (insert j S) - F S)
    (S T : Finset I) (hd : Disjoint S T) :
    F S + (∑ j ∈ T, m j) ≤ F (S ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T out ih =>
    have h : j ∉ S ∪ T := by
      rw [mem_union]
      exact fun u => u.elim (fun a => disjoint_left.mp hd a (mem_insert_self _ _)) out
    have a := ih (hd.mono_right (subset_insert _ _))
    have b := lo j (S ∪ T) h
    have c := mono (subset_insert j (S ∪ T))
    rw [sum_insert out,union_insert]
    omega

private theorem response_rigidity (G : Graph I) (F : I → Finset I → ℕ)
    (one : ∀ i, F i ∅ = 1) (mono : ∀ i, Monotone (F i))
    (law : ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
      G.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (cost : 2 * (∑ i, F i univ) ≤ 2 * Fintype.card I + ∑ i, ∑ j, G.q i j) :
    ∃ b : I → Bool, ∀ i j, b i = b j → G.q i j = 0 := by
  let d := fun i j S => F i (insert j S) - F i S
  have pick (i j) : ∃ S, j ∉ S ∧ ∀ T, j ∉ T → d i j S ≤ d i j T := by
    let s := univ.filter fun S : Finset I => j ∉ S
    obtain ⟨S,hS,h⟩ := exists_min_image s (d i j) ⟨∅,by simp [s]⟩
    exact ⟨S,(mem_filter.mp hS).2,fun T ht => h T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
  choose D out low using pick
  let m := fun i j => d i j (D i j)
  have add (i) (S T : Finset I) (h : Disjoint S T) :
      F i S + (∑ j ∈ T, m i j) ≤ F i (S ∪ T) :=
    response_sum (F i) (m i) (mono i) (low i) S T h
  have row (i) : 1 + (∑ j, m i j) ≤ F i univ := by
    simpa only [one,empty_union] using add i ∅ univ (disjoint_empty_left _)
  have edge (i j) : G.q i j ≤ m i j + m j i := by
    by_cases e : i = j
    · subst j
      simp [G.diag]
    exact (law i j e _ _ (out i j) (out j i)).trans (Nat.add_le_add
      (Nat.div_le_self _ _) (Nat.div_le_self _ _))
  have rc := sum_le_sum (s := univ) fun i _ => row i
  have ec := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => edge i j
  have a := rc
  have b := ec
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at a b
  rw [show (∑ i, ∑ j, m j i) = ∑ i, ∑ j, m i j from sum_comm] at b
  have rows (i) : 1 + (∑ j, m i j) = F i univ :=
    (sum_eq_sum_iff_of_le (fun r _ => row r)).mp (le_antisymm rc (by
      simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
      omega)) i (mem_univ i)
  have edges (i j) : G.q i j = m i j + m j i := by
    have eq := (sum_eq_sum_iff_of_le (fun r _ =>
      sum_le_sum (s := univ) fun k _ => edge r k)).mp (le_antisymm ec (by
        simp only [sum_add_distrib]
        rw [show (∑ i, ∑ j, m j i) = ∑ i, ∑ j, m i j from sum_comm]
        omega)) i (mem_univ i)
    exact (sum_eq_sum_iff_of_le (fun k _ => edge i k)).mp eq j (mem_univ j)
  have exactRow (i) (S : Finset I) : F i S = 1 + ∑ j ∈ S, m i j := by
    have bot := add i ∅ S (disjoint_empty_left _)
    have top := add i S (univ \ S) disjoint_sdiff
    rw [one,empty_union] at bot
    rw [union_sdiff_of_subset (subset_univ _),← rows] at top
    have eq := sum_sdiff (f := m i) (subset_univ S)
    omega
  refine color_increases G m edges ?_
  intro i j k e u v
  have ne : i ≠ j := by
    rintro rfl
    have z := edges i i
    rw [G.diag] at z
    omega
  have h := law i j ne ∅ {k} (notMem_empty _) (by simpa using e)
  have sub := Nat.div_lt_self u (show 1 < 1 + m j k by omega)
  rw [edges,one,insert_empty_eq,exactRow i {j},exactRow j (insert i {k}),exactRow j {k},
    sum_insert (by simpa using e : i ∉ ({k} : Finset I)),sum_singleton,sum_singleton,Nat.div_one] at h
  have z : 1 + m i j - 1 = m i j := by omega
  rw [z] at h
  omega

/-- A winning word at the vertex-plus-edge bound forces bipartite support.
The edge sum counts both directions. -/
theorem delay_base_rigidity {J : Type v} [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ))
    (cost : 2 * (∑ j, w j) ≤ 2 * Fintype.card I + ∑ i, ∑ k, G.q i k) :
    ∃ b : I → Bool, ∀ i j, b i = b j → G.q i j = 0 := by
  obtain ⟨leg,win,card⟩ := positions G g hg w hw
  obtain ⟨F,_,one,mono,bound,law⟩ := prefix_law G _ leg win
  rw [card] at bound
  exact response_rigidity G F one mono law ((Nat.mul_le_mul_left 2 bound).trans cost)

/-- On nonbipartite support an order within one unit of the edge bound
attains the unrestricted minimum. -/
theorem delay_one_extra (G : Graph I)
    (odd : ¬ ∃ b : I → Bool, ∀ i j, b i = b j → G.q i j = 0)
    (f : I → ℕ) (hf : Function.Injective f)
    (cost : 2 * (∑ i, paths G f i) ≤ 2 * Fintype.card I + (∑ i, ∑ k, G.q i k) + 2) :
    Cheapest G f ∧ Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
          (∑ i, paths G f i) ≤ ∑ j, w j := by
  refine ⟨⟨hf,?_⟩,legal_gains (order_form G f hf),unit_totals G f,?_⟩
  · intro t ht
    by_contra! h
    exact odd (delay_base_rigidity G _ (legal_gains (order_form G t ht)) (paths G t)
      (fun i => (unit_totals G t i).symm ▸ one_pos) (by omega))
  · intro J _ g hg w hw
    by_contra! h
    exact odd (delay_base_rigidity G g hg w hw (by omega))

#print axioms delay_base_rigidity
#print axioms delay_one_extra
end Replication.GraphMargin
