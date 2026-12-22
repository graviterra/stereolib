import TetraStereo.Replication.SplitPotential
import TetraStereo.Replication.SplitReverse
import TetraStereo.Replication.SplitUniform
import TetraStereo.Replication.DelayTriangleActive
import TetraStereo.Replication.DelayPositions
import TetraStereo.Replication.DelayPrefix

/-!
# A lower bound on dense heterogeneous graphs

One may keep any smaller graph whose path counts grow at least by
the incident factor on every oriented edge for the selected ranking.
A uniform complete graph always satisfies this condition.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A single ranking works for every qualifying comparison graph. -/
theorem delay_potential (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ f : I → ℕ, (∀ i j, 0 < G.q i j → f i ≠ f j) ∧
      ∀ H : Graph I, (∀ i j, H.q i j ≤ G.q i j) →
        (∀ i j, f j < f i → 0 < H.q i j →
          (H.q i j + 1) * paths H f j ≤ paths H f i) →
        2 * (∑ i, paths H f i) + (∑ i, ∑ j, (G.q i j - H.q i j)) ≤ 2 * ∑ j, w j := by
  obtain ⟨leg,win,card⟩ := positions G g hg w hw
  obtain ⟨d,_,bound,edge⟩ :=
    activation G.q G.diag G.symm _ leg.single win (prefix_block G _ leg)
  obtain ⟨R,h⟩ := SplitFlow.direct G d (by
    intro i j pos
    have e := edge i j pos
    unfold SplitFlow.Can
    rw [G.symm j i]
    exact e)
  obtain ⟨r,hr⟩ := SplitFlow.rank h
  obtain ⟨f,rev,_⟩ := reverse_cost G r
  have arrow (i j) (a : R i j) : f j < f i ∧ SplitFlow.Can G d i j :=
    ⟨(rev _ _).mpr (hr i j a),(h.1 i j a).2.1⟩
  refine ⟨f,fun i j pos => ?_,fun H le rise => ?_⟩
  · rcases h.2 i j pos with a|a
    · exact (arrow i j a).1.ne'
    exact (arrow j i a).1.ne
  · rw [card] at bound
    exact (SplitFlow.potential f (fun i j pos =>
      (h.2 i j pos).imp (arrow i j) (arrow j i)) le rise).trans (Nat.mul_le_mul_left _ bound)

def constantGraph (I : Type*) (q : ℕ) : Graph I where
  q i j := if i = j then 0 else q
  symm i j := by simp [eq_comm]
  diag i := by simp

omit [Fintype I] in
theorem constantGraph_edge (q : ℕ) (i j : I) (ne : i ≠ j) :
    (constantGraph I q).q i j = q := if_neg ne

/-- The geometric sum for the common minimum plus every excess edge unit. -/
theorem delay_dense (G : Graph I) (q : ℕ) (pos : 0 < q)
    (base : ∀ i j, i ≠ j → q ≤ G.q i j)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    2 * (∑ k ∈ range (Fintype.card I), (q+1)^k) +
      (∑ i, ∑ j, (G.q i j - q)) ≤ 2 * ∑ j, w j := by
  obtain ⟨f,strict,price⟩ := delay_potential G g hg w hw
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact strict i j (pos.trans_le (base i j ne)) eq
  let H := constantGraph I q
  have le (i j) : H.q i j ≤ G.q i j := by
    by_cases ne : i = j
    · subst j; simp [H.diag]
    rw [show H.q i j = q from constantGraph_edge q i j ne]
    exact base i j ne
  have eq (i j) : G.q i j - H.q i j = G.q i j - q := by
    by_cases ne : i = j
    · subst j; simp [G.diag]
    rw [show H.q i j = q from constantGraph_edge q i j ne]
  have z := price H le (fun i j e _ =>
    SplitFlow.rise_uniform H q (constantGraph_edge q) f i j e)
  simpa only [eq,uniform_sum H q (constantGraph_edge q) f inj] using z

#print axioms delay_potential
#print axioms constantGraph_edge
#print axioms delay_dense
end Replication.GraphMargin
