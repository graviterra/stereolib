import TetraStereo.Replication.PrunePlane
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
Graviterra. Charge each indispensable auxiliary inequality to a subspace
given by a small unordered set of label equations. This counts arbitrary
weak signed tests on the labels, so it controls all roots together.
-/
noncomputable section
namespace Replication.Prune
open Finset Module

variable {I J E : Type} [AddCommGroup E] [Module ℝ E]
  {A : J → E →ₗ[ℝ] ℝ} {L : I → E →ₗ[ℝ] ℝ} {V : Submodule ℝ E}

theorem descend [Fintype I] {j : J} (hv : feasible A V) (hj : needed L A V j) :
    ∃ i, V ⊓ LinearMap.ker (L i) < V ∧ needed L A (V ⊓ LinearMap.ker (L i)) j := by
  classical
  obtain ⟨c,x,hx,cx,ax,hn⟩ := hj
  obtain ⟨y,hy,ay⟩ := hv
  let F (i : I) (p : E) := c i * L i p
  let D := univ.filter fun i => F i y < 0
  have non : D.Nonempty := by
    by_contra nd
    exact hn ⟨y,hy,fun i => le_of_not_gt (fun bad =>
      nd ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩),ay⟩
  let r (i : I) := F i x / -F i y
  obtain ⟨i,hi,hle⟩ := exists_min_image D r non
  have neg : F i y < 0 := (mem_filter.mp hi).2
  have hp : 0 ≤ r i := div_nonneg (cx i) (neg_nonneg.mpr neg.le)
  have cn : c i ≠ 0 := by
    intro he
    simp [F,he] at neg
  have touch : L i (x + r i • y) = 0 := by
    have he : r i * -F i y = F i x := div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
    apply (mul_eq_zero.mp (show c i * L i (x + r i • y) = 0 from ?_)).resolve_left cn
    rw [map_add,map_smul,smul_eq_mul]
    unfold F at he
    linarith
  refine ⟨i, lt_of_le_not_ge inf_le_left ?_, c, x + r i • y,
    ⟨V.add_mem hx (V.smul_mem _ hy), touch⟩, ?_, ?_, ?_⟩
  · intro bad
    have hz : L i y = 0 := (bad hy).2
    simp [F, hz] at neg
  · intro k
    have hh : 0 ≤ F k x + r i * F k y := by
      rcases lt_or_ge (F k y) 0 with h | h
      · have le := (le_div_iff₀ (neg_pos.mpr h)).mp
          (show r i ≤ F k x / -F k y from hle k (mem_filter.mpr ⟨mem_univ _,h⟩))
        linarith
      exact add_nonneg (cx k) (mul_nonneg hp h)
    rw [map_add,map_smul,smul_eq_mul]
    unfold F at hh
    linarith
  · intro k hk
    rw [map_add,map_smul,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (ax k hk) (mul_nonneg hp (ay k).le)
  · rintro ⟨z,hz,hc,ha⟩
    exact hn ⟨z,hz.1,hc,ha⟩

def cut (L : I → E →ₗ[ℝ] ℝ) (V : Submodule ℝ E) (s : Finset I) : Submodule ℝ E where
  carrier := {x | x ∈ V ∧ ∀ i ∈ s, L i x = 0}
  zero_mem' := ⟨V.zero_mem, fun _ _ => map_zero _⟩
  add_mem' := fun hx hy => ⟨V.add_mem hx.1 hy.1,
    fun i hi => by rw [map_add,hx.2 i hi,hy.2 i hi,zero_add]⟩
  smul_mem' := fun t _ hx => ⟨V.smul_mem t hx.1,
    fun i hi => by rw [map_smul,hx.2 i hi,smul_zero]⟩

theorem terminal [Fintype I] [FiniteDimensional ℝ E] {j : J} (D : ℕ)
    (dim : finrank ℝ V ≤ D) (hj : needed L A V j) :
    ∃ s : Finset I, s.card ≤ D - 2 ∧ finrank ℝ (cut L V s) + s.card ≤ D ∧
      (¬feasible A (cut L V s) ∨ finrank ℝ (cut L V s) ≤ 2) ∧ needed L A (cut L V s) j := by
  classical
  induction D using Nat.strong_induction_on generalizing V with
  | h D ih =>
    by_cases stop : ¬feasible A V ∨ finrank ℝ V ≤ 2
    · have emp : cut L V ∅ = V := by
        ext x
        change (x ∈ V ∧ ∀ i ∈ (∅ : Finset I), L i x = 0) ↔ x ∈ V
        simp
      refine ⟨∅, by simp, ?_⟩
      rw [emp,card_empty,add_zero]
      exact ⟨dim,stop,hj⟩
    push Not at stop
    obtain ⟨i,hi,desc⟩ := descend stop.1 hj
    have lt := Submodule.finrank_lt_finrank_of_lt hi
    have bound := stop.2
    obtain ⟨s,hs,hr,fin,hjs⟩ := ih (D-1) (by omega) (V := V ⊓ LinearMap.ker (L i))
      (by omega) desc
    have eq : cut L V (insert i s) = cut L (V ⊓ LinearMap.ker (L i)) s := by
      ext x
      change (x ∈ V ∧ ∀ k ∈ insert i s, L k x = 0) ↔
        ((x ∈ V ∧ L i x = 0) ∧ ∀ k ∈ s, L k x = 0)
      simp [and_assoc]
    have hcard := card_insert_le i s
    refine ⟨insert i s, by omega, ?_⟩
    rw [eq]
    exact ⟨by omega, fin, hjs⟩

def budget (n D : ℕ) : ℕ :=
  ∑ r ∈ range (D-2+1), n.choose r * max 2 (D+1-r)

/-- The dependence on the number of label tests has degree at most D - 2
for any fixed dimension D of the space of homogeneous separators. -/
theorem active_bound [Fintype I] [Fintype J] [FiniteDimensional ℝ E]
    (L : I → E →ₗ[ℝ] ℝ) (A : J → E →ₗ[ℝ] ℝ) {D : ℕ} (dim : finrank ℝ V ≤ D) :
    (active L A V).card ≤ budget (Fintype.card I) D := by
  classical
  let R (s : Finset I) : Finset J :=
    if finrank ℝ (cut L V s) + s.card ≤ D ∧
        (¬feasible A (cut L V s) ∨ finrank ℝ (cut L V s) ≤ 2)
    then active L A (cut L V s) else ∅
  have cap (s : Finset I) : (R s).card ≤ max 2 (D+1-s.card) := by
    unfold R
    split
    · rename_i h
      by_cases ne : feasible A (cut L V s)
      · exact (plane_bound L ne (h.2.resolve_left (not_not.mpr ne))).trans (le_max_left _ _)
      · have le := empty_bound L ne
        omega
    · simp
  let col (r : ℕ) := ((univ : Finset I).powersetCard r).biUnion R
  have count (r : ℕ) :
      (col r).card ≤ (Fintype.card I).choose r * max 2 (D+1-r) := by
    unfold col
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _s ∈ (univ : Finset I).powersetCard r, max 2 (D+1-r) :=
        sum_le_sum (fun s hs => by simpa only [(mem_powersetCard.mp hs).2] using cap s)
      _ = _ := by simp [card_powersetCard]
  have incl : active L A V ⊆ (range (D-2+1)).biUnion col := by
    intro j hj
    obtain ⟨s,hs,hr,stop,hn⟩ := terminal D dim (in_active.mp hj)
    have hR : j ∈ R s := by
      unfold R
      rw [if_pos ⟨hr,stop⟩]
      exact in_active.mpr hn
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨s,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,hR⟩⟩
  exact (card_le_card incl).trans (card_biUnion_le.trans (sum_le_sum (fun r _ => count r)))

#print axioms descend
#print axioms terminal
#print axioms active_bound

end Replication.Prune
