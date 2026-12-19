import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# When bond lengths distinguish a generic placement

Select any collection of candidate permutations and any undirected
measurement graph. Generic placements break all nonidentity candidates
exactly when each such candidate moves some measured unordered pair.
Indeed, vary an endpoint outside the comparison pair. Equality would
force it to stay on a sphere, which has empty interior even at radius zero.
The open dense breakers intersect in an open dense set.

This is true for every cycle with at least three sites, and more generally
whenever every vertex has at least two distinct neighbors. In particular
the graph may contain overlapping cycles. Distances vary with the full
three-dimensional placement. Fixed-distance constraints need a separate
argument about the allowed perturbations.
-/

namespace TetraStereo.Combinatorics.RingBoundary
open HexagonStrip

variable {I : Type} [Fintype I] (edge : I → I → Prop) (S : Set (Equiv.Perm I))

def Breaks : Set (I → V) :=
  {p | ∀ g ∈ S, (∀ i j, edge i j → ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2) → g = 1}

/-- A measured nonloop pair with its endpoint i outside the image pair. -/
def Moved (g : Equiv.Perm I) : Prop :=
  ∃ i j, edge i j ∧ i ≠ j ∧ g i ≠ i ∧ g j ≠ i

private def avoids (g : Equiv.Perm I) : Set (I → V) :=
  {p | (∀ i j, edge i j → ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2) → g = 1}

private theorem avoids_open (g : Equiv.Perm I) : IsOpen (avoids edge g) := by
  by_cases hg : g = 1
  · simp [avoids, hg]
  have hc : IsClosed {p : I → V | ∀ i j, edge i j →
      ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)
  simpa [avoids, hg, Set.compl_setOf] using hc.isOpen_compl

private theorem avoids_dense (g : Equiv.Perm I) (h : g ≠ 1 → Moved edge g) :
    Dense (avoids edge g) := by
  classical
  by_cases hg : g = 1
  · simp [avoids, hg]
  obtain ⟨i,j,hij,hn,hi,hj⟩ := h hg
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨p,hp⟩
  have ct : Continuous (fun v : V => Function.update p i v) :=
    continuous_const.update i continuous_id
  have nonempty : ((fun v : V => Function.update p i v) ⁻¹' U).Nonempty :=
    ⟨p i, by simpa using hp⟩
  have ds := interior_eq_empty_iff_dense_compl.mp
    (interior_sphere' (p j) ‖p (g i) - p (g j)‖)
  obtain ⟨v,hv,huv⟩ := ds.exists_mem_open (hu.preimage ct) nonempty
  refine ⟨Function.update p i v, huv, fun fixed => ?_⟩
  have he := fixed i j hij
  rw [Function.update_of_ne hi, Function.update_of_ne hj, Function.update_self,
    Function.update_of_ne hn.symm, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at he
  exact (hv (Metric.mem_sphere.mpr ((dist_eq_norm v (p j)).trans he.symm))).elim

omit [Fintype I] in
private theorem breaks_eq : Breaks edge S = ⋂ g : S, avoids edge g.val := by
  ext p
  simp [Breaks, avoids]

theorem open_breaks : IsOpen (Breaks edge S) := by
  classical
  rw [breaks_eq]
  exact isOpen_iInter_of_finite fun g => avoids_open edge g.val

theorem dense_breaks (h : ∀ g ∈ S, g ≠ 1 → Moved edge g) : Dense (Breaks edge S) := by
  classical
  rw [breaks_eq]
  exact dense_iInter_of_isOpen (fun g => avoids_open edge g.val)
    (fun g => avoids_dense edge g.val (h _ g.property))

omit [Fintype I] in
theorem moved_of_witness (symm : ∀ i j, edge i j → edge j i)
    (witness : (Breaks edge S).Nonempty) (g : Equiv.Perm I) (hg : g ∈ S) (hne : g ≠ 1) :
    Moved edge g := by
  obtain ⟨p,hp⟩ := witness
  by_contra bad
  apply hne
  apply hp g hg
  intro i j hij
  by_cases h : i = j
  · simp [h]
  have first : g i = i ∨ g j = i := by
    by_contra! neg
    exact bad ⟨i,j,hij,h,neg.1,neg.2⟩
  have last : g j = j ∨ g i = j := by
    by_contra! neg
    exact bad ⟨j,i,symm i j hij,Ne.symm h,neg.1,neg.2⟩
  rcases first with a | a <;> rcases last with b | b
  · rw [a,b]
  · exact (h (a.symm.trans b)).elim
  · exact (h (a.symm.trans b)).elim
  · rw [a,b,norm_sub_rev]

/-- A single successful placement suffices for density. If a nonidentity
candidate fixes every unordered pair, no placement can distinguish it. -/
theorem dense_breaks_iff (symm : ∀ i j, edge i j → edge j i) :
    Dense (Breaks edge S) ↔ ∀ g ∈ S, g ≠ 1 → Moved edge g :=
  ⟨fun h => moved_of_witness edge S symm h.nonempty, dense_breaks edge S⟩

theorem dense_iff_breaks_nonempty (symm : ∀ i j, edge i j → edge j i) :
    Dense (Breaks edge S) ↔ (Breaks edge S).Nonempty :=
  ⟨fun h => h.nonempty, fun w => dense_breaks edge S (moved_of_witness edge S symm w)⟩

theorem open_bond_asymmetric :
    IsOpen {p : I → V | ∀ g : Equiv.Perm I, (∀ i j, edge i j →
      ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2) → g = 1} := by
  simpa [Breaks] using open_breaks edge Set.univ

theorem dense_bond_asymmetric (rich : ∀ i k, ∃ j, edge i j ∧ i ≠ j ∧ j ≠ k) :
    Dense {p : I → V | ∀ g : Equiv.Perm I, (∀ i j, edge i j →
      ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2) → g = 1} := by
  have h (g : Equiv.Perm I) (_ : g ∈ (Set.univ : Set (Equiv.Perm I))) (hg : g ≠ 1) :
      Moved edge g := by
    obtain ⟨i,hi⟩ : ∃ i, g i ≠ i :=
      not_forall.mp fun he => hg (Equiv.ext he)
    obtain ⟨j,hij,hn,ha⟩ := rich i (g.symm i)
    exact ⟨i,j,hij,hn,hi,fun e => ha (g.apply_eq_iff_eq_symm_apply.mp e)⟩
  simpa [Breaks] using dense_breaks edge Set.univ h

def cycleBond {n : ℕ} (i j : ZMod n) := j = i+1 ∨ j = i-1

theorem cycle_rich {n : ℕ} (hn : 3 ≤ n) :
    ∀ i k : ZMod n, ∃ j, cycleBond i j ∧ i ≠ j ∧ j ≠ k := by
  intro i k
  have one : (1 : ZMod n) ≠ 0 := by
    intro he
    have dvd := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using he)
    exact (by omega : ¬ n ≤ 1) (Nat.le_of_dvd (by decide) dvd)
  have two : (1 : ZMod n) + 1 ≠ 0 := by
    intro he
    have dvd := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa [one_add_one_eq_two] using he)
    exact (by omega : ¬ n ≤ 2) (Nat.le_of_dvd (by decide) dvd)
  by_cases h : i+1 = k
  · refine ⟨i-1, Or.inr rfl, fun eq => one ?_, fun eq => two ?_⟩
    · exact (sub_eq_self.mp eq.symm)
    · have e : i - 1 = i + 1 := eq.trans h.symm
      have c : i = i + (1 + 1) := by rw [← add_assoc, ← e, sub_add_cancel]
      exact add_left_cancel (c.symm.trans (add_zero i).symm)
  · exact ⟨i+1, Or.inl rfl, fun eq => one (add_left_cancel (eq.symm.trans (add_zero i).symm)), h⟩

theorem cycle_dense {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Dense {p : ZMod n → V | ∀ g : Equiv.Perm (ZMod n), (∀ i j, cycleBond i j →
      ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2) → g = 1} :=
  dense_bond_asymmetric cycleBond (cycle_rich hn)

assert_kernel_only open_breaks
assert_kernel_only dense_breaks
assert_kernel_only moved_of_witness
assert_kernel_only dense_breaks_iff
assert_kernel_only dense_iff_breaks_nonempty
assert_kernel_only open_bond_asymmetric
assert_kernel_only dense_bond_asymmetric
assert_kernel_only cycle_rich
assert_kernel_only cycle_dense

end TetraStereo.Combinatorics.RingBoundary
