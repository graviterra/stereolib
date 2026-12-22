import TetraStereo.Gaussian.ScalarEmbedding
import TetraStereo.Gaussian.ScalarSevenExact
import TetraStereo.Gaussian.ShearDyadicHomogeneity

/-!
# Graviterra — vector conjugacy is exactly the completed exchange test

A subdiagram can be chosen before running the criterion. An embedding
in one direction implies the existence of a rational linear involution
preserving all ranks of the joint completion. The embedding itself need
not extend to that involution.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Function Hat Gaussian ScalarTerms ScalarTable ScalarJoint
variable {S : Hat.System} [Module ℚ (Space S)] {D A : Old (Space S)}
  {X Y : Space S →+ Space S}
  {E : Type} {C : E → Space S →+ Space S} {q : ℕ → E} {U : ℕ → Space S →+ Space S}

theorem embed_of_same (h : SameOldOrbit D X Y) : Embeds D Y X := by
  obtain ⟨g,he,hg⟩ := SameOldOrbit.symm h
  exact ⟨g,he,hg⟩

variable (M : Setup (ambient S) D C q U)
include M
omit [Module ℚ (Space S)] in
theorem narrower (sub : ScalarJoint.Contains A D) : Setup (ambient S) A C q U := by
  refine ⟨M.ranks,fun {_} [_] {_} hp => M.old (sub hp),M.inj,M.ordinary,M.joint,M.commute,
    fun c {_} [_] {_} hp => M.keepC c (sub hp),
    fun j {_} [_] {_} hp => M.keepU j (sub hp),?_⟩
  intro j
  obtain ⟨L,hl,h,hu,hc⟩ := M.orbit j
  exact ⟨L,hl,fun {_} [_] {_} hp => h (sub hp),hu,hc⟩

variable (l : WithLinear D ℚ) (cl : ScalarGenerated.Closed (ambient S) D)
  (oldq : ∀ j, D.has (ScalarTerms.graph (C (q j))))

include l cl oldq

theorem orbit_iff (c : E) :
    SameOldOrbit D (U 0) (C c) ↔ Agrees (ranked S) D (U 0) (C c) := by
  constructor
  · intro h
    exact of_embedding M l cl (M.ordinary.has c) (embed_of_same h)
  intro a
  obtain ⟨j,hj⟩ := (swap_iff M l oldq c).mp a
  exact (motion_interchange hj).orbit

theorem embedding_iff (c : E) :
    Embeds D (C c) (U 0) ↔ Agrees (ranked S) D (U 0) (C c) :=
  ⟨fun h => of_embedding M l cl (M.ordinary.has c) h,
    fun a => embed_of_same ((orbit_iff M l cl oldq c).mpr a)⟩

theorem avoids_iff (c : E) :
    Avoids D (C c) ↔ Agrees (ranked S) D (U 0) (C c) := by
  constructor
  · intro a
    exact agrees M.old cl (admissible M l) ⟨M.ordinary.has c,M.keepC c,a⟩
  intro h
  exact Embeds.avoids ((embedding_iff M l cl oldq c).mpr h) (admissible M l).avoids

theorem upgrade (c : E) :
    Embeds D (C c) (U 0) ↔ ∃ J, Motion D (pairOp (U 0) (C c)) J :=
  (embedding_iff M l cl oldq c).trans (swap_iff M l oldq c)

theorem exact_orbit (c : E) :
    SameOldOrbit D (U 0) (C c) ↔ ∃ J, Motion D (pairOp (U 0) (C c)) J :=
  (orbit_iff M l cl oldq c).trans (swap_iff M l oldq c)

#print axioms narrower
#print axioms orbit_iff
#print axioms embedding_iff
#print axioms avoids_iff
#print axioms upgrade
#print axioms exact_orbit

end Graviterra.ScalarChain
end
