import TetraStereo.Combinatorics.UniversalOrbitPuckerGate
import TetraStereo.Combinatorics.UniversalOrbitGeometrySignSolve

/-!
# An asymmetric restriction where a direct mirror path is impossible

Two quadrants use different laboratory positions for the same vertex.
Each has a continuous choice of hand. The choices cannot be made
consistent with all proper matches and mirror matches simultaneously.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

open HexagonStrip HexagonCage UniversalStereo Mirror
namespace Cut

def height (p : Axes) (i : Fin 5) := volumeAt 0 (decode p) 1 4 i

def window : Formula (XYZ (Fin 5)) :=
  let o := Expr.var (0,0)
  let z := anchoredVolume 0 1 4 2
  let w := anchoredVolume 0 1 4 3
  request.and ((Formula.le 0 w).and
    (((Formula.eq o 0).and (.le 0 z)).or ((Formula.eq o 1).and (.le z 0))))

def D := domain window
def C := locus labelled D

theorem mem (p : Axes) : p ∈ D ↔ p ∈ space ∧ 0 ≤ height p 3 ∧
    (p (0,0) = 0 ∧ 0 ≤ height p 2 ∨ p (0,0) = 1 ∧ height p 2 ≤ 0) := by
  change window.Holds p ↔ request.Holds p ∧ _
  simp [window,height]

theorem inside {p : Axes} (h : p ∈ D) : p ∈ C :=
  ⟨h,(chiral_injective labelled p (fun _ _ e => Fin.ext e)).mpr
    (chiral ((in_space _).mp ((mem p).mp h).1))⟩

theorem frozen {p q : Axes} (path : JoinedIn D p q) : p (0,0) = q (0,0) := by
  have sq (r : Axes) (h : r ∈ D) : (r (0,0) - 1/2)^2 = 1/4 := by
    rcases ((mem _).mp h).2.2 with h|h <;> rw [h.1] <;> norm_num
  have eq := constant_square
    (isPathConnected_pathComponentIn path.source_mem).isConnected.isPreconnected
    (mem_pathComponentIn_self path.source_mem) path
    (g := fun r => r (0,0) - 1/2) (by fun_prop)
    (fun r hr => (sq p path.source_mem).trans (sq r (JoinedIn.target_mem hr)).symm)
  linarith only [eq]

theorem flip {p q : Axes} (h : orbit labelled false q = orbit labelled false (-p))
    (i : Fin 5) : height q i = -height p i := by
  obtain ⟨π,hπ,a⟩ := orbit_proper_iff.mp h
  have e : π = Equiv.refl _ := Equiv.ext fun i => Fin.ext (hπ.1 i)
  subst π
  change Proper (decode q) (-decode p) at a
  rw [height,height,((sameShape_iff 0 _ _).mpr a).2,Atlas.volume_neg]

theorem no_path (p : Axes) : ¬ linked labelled D p := by
  rintro ⟨q,e,path⟩
  obtain ⟨hp,vp,cp⟩ := (mem p).mp path.source_mem
  obtain ⟨_,vq,cq⟩ := (mem q).mp path.target_mem
  have eq := frozen path
  have zero : height p 3 = 0 := by linarith only [vp,vq,flip e 3]
  have also : height p 2 = 0 := by
    rcases cp with a|a <;> rcases cq with b|b <;>
      linarith only [a.1,a.2,b.1,b.2,eq,flip e 2]
  exact (spatial ((in_space p).mp hp)).elim (fun a => a also) (fun a => a zero)

theorem no_bypass : occurs allSites labelled window .bypass = false := by
  rw [← Bool.not_eq_true,occurs_iff _ _ _ sites_full]
  rintro ⟨p,_,b⟩
  exact no_path p (bypass_linked _ _ _ b)

assert_kernel_only mem
assert_kernel_only inside
assert_kernel_only frozen
assert_kernel_only flip
assert_kernel_only no_path
assert_kernel_only no_bypass
end Cut
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
