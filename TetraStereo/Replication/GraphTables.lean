import TetraStereo.Replication.GraphEdges
import TetraStereo.Replication.GraphSupport

/-!
# Reduction from arbitrary score tables to one probe per vertex

Positive single gains are bounded by one. There is no lower bound on
negative gains. A graph specifies an individual forbidden length per pair.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- All words through the specified length, including repeated probes. -/
structure Legal (G : Graph I) (g : I → J → ℝ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0

/-- Every positive margin, scaled to unit totals, admits a bounded graph form. -/
theorem reduce_table (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (u : J → ℝ) (hu : 0 ≤ u) (hw : ∀ i, 1 ≤ ∑ j, g i j * u j) :
    ∃ L x, Form G L ∧ 0 ≤ x ∧ step L x ≤ x ∧ (∑ i, x i) ≤ ∑ j, u j := by
  classical
  obtain ⟨f,x,_,hf,hx,hc,hr⟩ := compress g u hu hw hg.single
  let U : I → I → ℝ := fun i j => (if i = j then 1 else 0) - g i (f j) / g i (f i)
  have hn (i j : I) : 0 ≤ U i j := by
    by_cases e : i = j
    · subst j
      simp [U, (hf i).ne']
    · have z : g i (f j) ≤ 0 := le_of_not_gt fun h => e (hg.single _ _ _ h (hf j))
      simpa [U,e] using neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg z (hf i).le)
  have hs : step U x ≤ x := by
    intro i
    have z : 1 ≤ (∑ j, g i (f j) * x j) / g i (f i) :=
      (one_le_div (hf i)).mpr ((hg.cap i _).trans (hr i))
    have e : ∑ j, U i j * x j = x i - (∑ j, g i (f j) * x j) / g i (f i) := by
      simp [U,sub_mul,ite_mul,sum_sub_distrib,div_mul_eq_mul_div]
      simp only [div_eq_mul_inv, sum_mul]
    unfold step
    rw [e]
    linarith
  have aux (i k : I) (e : i ≠ k) (m n : ℕ)
      (h : g i (f i) * m + g i (f k) * n ≤ 0) : (m:ℝ) ≤ U i k * n := by
    simp only [U, if_neg e, zero_sub, neg_mul, div_mul_eq_mul_div, ← neg_div]
    apply (le_div_iff₀ (hf i)).mpr
    linarith
  have hb (i k : I) (e : i ≠ k) : Blocks (G.q i k) (U i k) (U k i) := by
    intro m n hm
    let w := fun j => (if j = f i then m else 0) + (if j = f k then n else 0)
    have z := hg.block i k e w (by simpa [w,sum_add_distrib] using hm)
    simp [w,mul_add,mul_ite,sum_add_distrib] at z
    exact z.imp (aux i k e m n) (fun h => aux k i e.symm n m (by rwa [add_comm]))
  obtain ⟨L,hL,h⟩ := refine_table G U x hn hs hx hb
  exact ⟨L,x,hL,hx,h,hc⟩

variable [DecidableEq I]

def gains (L : I → I → ℝ) (i j : I) : ℝ := (if i = j then 1 else 0) - L i j

theorem gains_sum (L : I → I → ℝ) (x : I → ℝ) (i : I) :
    ∑ j, gains L i j * x j = x i - ∑ j, L i j * x j := by
  simp [gains,sub_mul,ite_mul,sum_sub_distrib]

theorem legal_gains {G : Graph I} {L : I → I → ℝ} (h : Form G L) :
    Legal G (gains L) := by
  have hn (i j) := (h.2 i j).cell.nn
  have only (i j) (e : 0 < gains L i j) : i = j := by
    by_contra z
    simp only [gains, if_neg z] at e
    linarith [hn i j]
  refine ⟨fun i j => ?_, fun i k j a b => (only i j a).trans (only k j b).symm, ?_⟩
  · unfold gains
    split <;> linarith [hn i j]
  intro i k e w hw
  have z := sum_le_sum_of_subset_of_nonneg (f := w)
    (subset_univ ({i,k} : Finset I)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair e] at z
  have neg (u v : I) (ht : (w u:ℝ) ≤ L u v * w v) :
      (∑ j, gains L u j * (w j:ℝ)) ≤ 0 := by
    rw [gains_sum]
    exact sub_nonpos.mpr (ht.trans (single_le_sum (f := fun j => L u j * (w j:ℝ))
      (fun j _ => mul_nonneg (hn u j) (Nat.cast_nonneg _)) (mem_univ v)))
  exact ((h.2 i k).blocks _ _ (z.trans hw)).imp (neg i k) (neg k i)

#print axioms reduce_table
#print axioms legal_gains
#print axioms gains_sum
end Replication.GraphMargin
