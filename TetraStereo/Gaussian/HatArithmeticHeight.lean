import TetraStereo.Gaussian.HatArithmeticHomogeneous

/-!
# Graviterra — the scalar height of a vector

A vector's height is the rank of the least scalar kernel containing
it. All heights from zero to one occur. Center-linear endomorphisms
can send a vector to exactly the vectors of at most its height, and
the automorphism orbits are exactly the height levels.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

local instance (priority := high) asModule : Module (Center S) (Space S) := action S

def height (x : Space S) := weight (cyclic x)

include d hn

theorem height_witness (x : Space S) :
    ∃ a : Center S, cyclic x = {y | a.val y = 0} ∧ (valuation d hn).v a = height x :=
  kernel_at d hn (cyclic_single d hn x) (fun T y hy a ha => kernel_invariant a T y (hy a ha))

theorem test_height (x : Space S) (a : Center S) :
    a.val x = 0 ↔ height x ≤ (valuation d hn).v a := by
  obtain ⟨b,hb,he⟩ := height_witness d hn x
  constructor
  · intro h
    have hp : cyclic x ⊆ {y | a.val y = 0} := fun _ hy => hy a h
    have hq := (scalar_data d hn a).2
    rw [← hq.2]
    unfold height
    rcases eq_or_ne (cyclic x) {y | a.val y = 0} with e|e
    · rw [e]
    exact (un_strict (cyclic_single d hn x) hq.1 hp e).le
  exact fun h => kernel_le d hn (he.trans_le h) (hb.subset (fun _ h => h))

theorem order (x y : Space S) : y ∈ cyclic x ↔ height y ≤ height x := by
  constructor
  · intro h
    obtain ⟨a,ha,hv⟩ := height_witness d hn x
    exact ((test_height d hn y a).mp (ha.subset h)).trans_eq hv
  exact fun h a ha => (test_height d hn y a).mpr (h.trans ((test_height d hn x a).mp ha))

theorem heights (x : Space S) : 0 ≤ height x ∧ height x ≤ 1 := by
  obtain ⟨a,_,ha⟩ := height_witness d hn x
  rw [← ha]
  exact (valuation d hn).bounds _

theorem realize_height {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ x : Unit → Space S, height (x ()) = r ∧
      hat (support x) = {y | height (y ()) ≤ r} := by
  obtain ⟨a,ha⟩ := full_interval d hn r hr hr'
  obtain ⟨⟨P,hP⟩,hP'⟩ := (scalar_data d hn a).2
  obtain ⟨x,hx,hg⟩ := generated P
  have he : hat (support x) = hat P :=
    Set.Subset.antisymm (support_le hx) (hg _ (support_mem x))
  have eq : cyclic (x ()) = un P := by
    obtain ⟨L,hL⟩ := cyclic_single d hn (x ())
    refine Set.Subset.antisymm ?_ (fun y hy => hL.subset ?_)
    · intro y hy
      exact hP.symm.subset (hy a (hP.subset (show x () ∈ un P from hx)))
    have mem : x () ∈ un L := hL.symm.subset (fun _ h => h)
    exact hg L mem (show (fun _ => y) ∈ hat P from hy)
  refine ⟨x,?_,?_⟩
  · unfold height
    rw [eq,hP,hP',ha]
  rw [he,← ha]
  ext y
  rw [← un_equiv,hP]
  exact test_height d hn _ _

theorem reachable (x y : Space S) :
    (∃ T : Module.End (Center S) (Space S), T x = y) ↔ height y ≤ height x := by
  have h : Tests (Center S) (Space S) := tests d hn
  rw [← order d hn x y]
  constructor
  · rintro ⟨T,rfl⟩ a ha
    exact kernel_invariant a T x ha
  intro hy
  obtain ⟨T,hT⟩ := (h.orbit (fun _ : Unit => x) (fun _ => y)).mpr (by
    intro a ha
    simp [row] at ha ⊢
    exact hy _ ha)
  exact ⟨T,congrFun hT ()⟩

theorem orbit_height (x y : Space S) :
    (∃ E : Space S ≃ₗ[Center S] Space S, E x = y) ↔ height x = height y := by
  constructor
  · rintro ⟨E,rfl⟩
    exact le_antisymm ((reachable d hn _ _).mp ⟨E.symm.toLinearMap,E.symm_apply_apply _⟩)
      ((reachable d hn _ _).mp ⟨E.toLinearMap,rfl⟩)
  intro he
  obtain ⟨f,hf⟩ := (reachable d hn x y).mpr he.ge
  obtain ⟨g,hg⟩ := (reachable d hn y x).mpr he.le
  letI := center_local d hn
  have h : Split (Center S) (Space S) := splitting d hn
  obtain ⟨E,hE⟩ := (h.tuple (fun _ : Unit => x) (fun _ => y)).mpr
    ⟨⟨f,funext fun _ => hf⟩,⟨g,funext fun _ => hg⟩⟩
  exact ⟨E,congrFun hE ()⟩

#print axioms height_witness
#print axioms test_height
#print axioms order
#print axioms realize_height
#print axioms reachable
#print axioms orbit_height

end Graviterra.Hat.Arithmetic.Vectors
