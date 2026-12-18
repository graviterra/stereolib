import TetraStereo.Combinatorics.UniversalMolClarParityAxis

/-! # A box for two phase conventions

The lower faces in coordinates k and h play different roles.
At k = 0 the boundary measurement collapses to a face of
codimension two. At h = 0 it is invariant under a nontrivial
simultaneous reflection. All other faces lie outside a sublevel
set of the k-th output.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter
open scoped Classical Topology
noncomputable section
variable {ι : Type*} {k h : ι} {R : Finset ι} {y z : Space ι} {M : ℝ}

def chamber (k h : ι) (z : Space ι) := 0 ≤ z k ∧ 0 ≤ z h

def lower (k h : ι) (M : ℝ) : Space ι := fun i => if i = k ∨ i = h then 0 else -M

def upper (ι : Type*) (M : ℝ) : Space ι := fun _ => M

def twist (R : Finset ι) (z : Space ι) : Space ι := fun i => if i ∈ R then -z i else z i

theorem in_chamber (u : z ∈ Set.Icc (lower k h M) (upper ι M)) : chamber k h z :=
  ⟨by simpa [lower] using u.1 k,by simpa [lower] using u.1 h⟩

theorem within (a : 0 < z k) (b : 0 < z h) (p : ∀ i, |z i| < M) :
    Between (lower k h M) (upper ι M) z := by
  intro i
  refine ⟨?_,(abs_lt.mp (p i)).2⟩
  unfold lower
  split
  · rcases ‹i = k ∨ i = h› with rfl|rfl <;> assumption
  exact (abs_lt.mp (p i)).1

theorem box_safe (u : z ∈ Set.Icc (lower k h M) (upper ι M)) (a : z k ≠ 0)
    (p : ∀ i, |z i| < M) : Safe (lower k h M) (upper ι M) h z := by
  refine ⟨fun i => (abs_lt.mp (p i)).2,fun i n => ?_⟩
  by_cases e : i = k
  · subst i
    simpa [lower] using lt_of_le_of_ne (in_chamber u).1 (Ne.symm a)
  simpa [lower,n,e] using (abs_lt.mp (p i)).1

theorem reflect_box (a : k ∉ R) (b : h ∉ R) (M : ℝ) (z : Space ι) :
    reflect (lower k h M) (upper ι M) R z = twist R z := by
  funext i
  by_cases e : i ∈ R
  · have n : i ≠ k := fun t => a (t ▸ e)
    have m : i ≠ h := fun t => b (t ▸ e)
    simp [reflect,twist,e,lower,upper,n,m]
  simp [reflect,twist,e]

variable [Fintype ι] {F : Space ι → Space ι} {A : Space ι ≃L[ℝ] Space ι}

theorem no_quadratic (c : ContDiff ℝ 1 F) (d : HasFDerivAt F A.toContinuousLinearMap y)
    (hy : y ∈ positive ι)
    (single : ∀ z, chamber k h z → F z = F y → z = y)
    (hom : ∀ r : ℝ, F (r • y) = (r * r) • F y) (live : 0 < F y k)
    (bounded : ∀ z, F z k ≤ F y k → ∀ i, |z i| < M)
    (t : h ≠ k) (a : k ∉ R) (b : h ∉ R) (rich : R.Nonempty)
    (fold : ∀ z, z h = 0 → F (twist R z) = F z)
    (turn : ∀ z, z k = 0 → ∃ w, w k = 0 ∧ w h = 0 ∧ F w = F z) : False := by
  obtain ⟨j,p⟩ := axis_up d hom hy live
  obtain ⟨s,near,q,avoid⟩ := avoid_direction A c t turn p y
  have inside := within (hy k) (hy h) (bounded y le_rfl)
  apply no_regular d inside c.continuous (fun z m => single z (in_chamber m))
    b rich _ near
  · intro z m r hr eq
    have sub : F z k ≤ F y k := by
      have e := congrFun eq k
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e
      exact sub_nonneg.mp (e.symm ▸ mul_nonneg hr q.le)
    refine box_safe m ?_ (bounded z sub)
    intro e
    by_cases n : r = 0
    · rw [n,zero_smul] at eq
      have f := single z (in_chamber m) (sub_eq_zero.mp eq).symm
      exact (hy k).ne (e.symm.trans (congrFun f k))
    exact avoid _ e _ n eq
  · intro z _ e
    rw [reflect_box a b]
    exact fold z (by simpa [lower] using e)

assert_kernel_only no_quadratic
end
end TetraStereo.Clar.Parity
