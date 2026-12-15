import TetraStereo.Combinatorics.UniversalPlaneAssembly
import TetraStereo.Combinatorics.UniversalPlanePhase
import TetraStereo.Combinatorics.UniversalPlaneBinaryBase

/-!
# Classification of the entire assembly for every common leg interval

A local witness must avoid the middle tip at the uniform threshold.
The constructive choice also avoids every other core point, including
at the two thresholds where its second coordinate can be zero. This
is what permits the independent choices to coexist in one placement.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonStrip HexagonCage
variable {n m : ℕ} (C : Fin m → Clause n) (l h : ℝ)

theorem system_allowed (ord : l ≤ h) : System C l h ↔ Allowed C l h := by
  constructor
  · rintro ⟨p,z,inj,rows,copy,legs⟩
    have pinj : Function.Injective p := fun _ _ e => Sum.inl.inj (inj
      (show Sum.elim p z (.inl _) = Sum.elim p z (.inl _) from e))
    obtain ⟨s,g,⟨R,d,_,eq⟩,ties⟩ := normalized C rows pinj copy
    let y := fun j => R (z j) + d
    have good : Legs l h (NAE.point (bits g)) y := by
      intro j k
      unfold y
      rw [← eq,add_sub_add_right_eq_sub,← map_sub,LinearIsometryEquiv.norm_map]
      exact legs j k
    refine ⟨s,fun j => ?_⟩
    have ne : y j ≠ Hub.tip (center n j) (eval g (slot n j 1)) := by
      rw [← tip_middle,← eq]
      intro e
      have clash : z j = p (.inr (slot n j 1)) := R.injective (add_right_cancel e)
      have bad := inj (show Sum.elim p z (.inr j) = Sum.elim p z (.inl _) from clash)
      contradiction
    have ok := Hub.permits_of_band ((legs_iff l h g y).mp good j) ne
    rw [ties,ties,ties] at ok
    exact ok
  rintro ⟨s,perms⟩
  obtain ⟨g,old,copy⟩ := extension C s
  let z := fun j : Fin m => Hub.witness (center n j) l h
    (eval g (slot n j 0)) (eval g (slot n j 1)) (eval g (slot n j 2))
  have spec (j : Fin m) : (center n j - 1 ≤ z j 0 ∧ z j 0 ≤ center n j + 1) ∧
      (z j 1 ≠ 0 ∨ |z j 2| < 1) ∧ Hub.Band (center n j) l h
        (eval g (slot n j 0)) (eval g (slot n j 1)) (eval g (slot n j 2)) (z j) := by
    apply Hub.witness_spec _ _ _ _ _ _ ord
    rw [copy,copy,copy]
    exact perms j
  refine ⟨NAE.point (bits g),z,layout_clear (fun j => (spec j).1)
    (fun j => (spec j).2.1),reads _,(wired_iff C g).mpr ?_,(legs_iff l h g z).mpr
      (fun j => (spec j).2.2)⟩
  exact fun j k => (copy j k).trans (old _).symm

theorem system_hard (ord : l ≤ h) (regime : Hard l h) :
    System C l h ↔ ∃ s, ∀ j, Accepts s (C j) :=
  (system_allowed C l h ord).trans (hard_iff C l h regime)

assert_kernel_only system_allowed
assert_kernel_only system_hard
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
