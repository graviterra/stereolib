import TetraStereo.Combinatorics.UniversalPlaneWires
import TetraStereo.Combinatorics.UniversalPlaneCopiesLayout

/-!
# One common placement for the full distance-only construction

A clause hub has exactly three distance readings and no anchor readings.
All other sites share the same three anchor rows. Each occurrence reads
one additional distance to its source literal. Only the three readings
per hub can vary in the interval version.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonStrip HexagonCage

variable {n m : ℕ} (C : Fin m → Clause n)
variable (l h : ℝ)

def Legs (p : Label (n+3*m) → V) (z : Fin m → V) :=
  ∀ j k, ‖z j - p (.inr (slot n j k))‖^2 ∈ Set.Icc l h

def System :=
  ∃ (p : Label (n+3*m) → V) (z : Fin m → V), Function.Injective (Sum.elim p z) ∧
    (frame _).Reads p ∧ Wired C p ∧ Legs l h p z

theorem legs_iff (g : Fin (n+3*m) → Bool) (z : Fin m → V) :
    Legs l h (NAE.point (bits g)) z ↔
      ∀ j, Hub.Band (center n j) l h (eval g (slot n j 0)) (eval g (slot n j 1))
        (eval g (slot n j 2)) (z j) := by
  unfold Legs
  apply forall_congr'
  intro j
  rw [Hub.Band,← tip_left,← tip_middle,← tip_right]
  exact ⟨fun a => ⟨a 0,a 1,a 2⟩,fun a k =>
    by fin_cases k; exact a.1; exact a.2.1; exact a.2.2⟩

theorem transform {p q : Label (n+3*m) → V} {z : Fin m → V}
    (mo : Proper p q) (ok : Legs l h p z) : ∃ y, Legs l h q y := by
  obtain ⟨R,b,_,e⟩ := mo
  refine ⟨fun j => R (z j) + b,fun j k => ?_⟩
  rw [← e,add_sub_add_right_eq_sub,← map_sub,LinearIsometryEquiv.norm_map]
  exact ok j k

theorem decode_system (hl : 0 ≤ l) (mem : 41/16 ∈ Set.Icc l h) (narrow : h-l < 1)
    (sys : System C l h) : ∃ s, ∀ j, Accepts s (C j) := by
  obtain ⟨p,z,inj,rows,copy,legs⟩ := sys
  have pinj : Function.Injective p := fun _ _ e => Sum.inl.inj (inj
    (show Sum.elim p z (.inl _) = Sum.elim p z (.inl _) from e))
  obtain ⟨s,g,mo,ties⟩ := normalized C rows pinj copy
  obtain ⟨y,good⟩ := transform l h mo legs
  refine ⟨s,fun j => ?_⟩
  have hit := ((Hub.band_iff _ _ _ _ _ _ hl mem).mp
    ⟨_,(legs_iff l h g y).mp good j⟩).resolve_right (not_le.mpr narrow)
  rw [ties,ties,ties] at hit
  exact hit

theorem encode_system (mem : 41/16 ∈ Set.Icc l h) (s : Fin n → Bool)
    (sat : ∀ j, Accepts s (C j)) : System C l h := by
  obtain ⟨g,old,copy⟩ := extension C s
  refine ⟨_,_,layout_injective (n:=n) (m:=m) g,reads (bits g),(wired_iff C g).mpr ?_,
    (legs_iff l h g (apex g)).mpr ?_⟩
  · exact fun j k => (copy j k).trans (old _).symm
  intro j
  have ok : ¬ (eval g (slot n j 0) = eval g (slot n j 1) ∧
      eval g (slot n j 1) = eval g (slot n j 2)) := by
    rw [copy,copy,copy]
    exact sat j
  obtain ⟨a,b,c⟩ := Hub.fits (center n j) _ _ _ ok
  unfold Hub.Band apex
  rw [a,b,c]
  exact ⟨mem,mem,mem⟩

theorem narrow_iff (hl : 0 ≤ l) (mem : 41/16 ∈ Set.Icc l h) (narrow : h-l < 1) :
    System C l h ↔ ∃ s, ∀ j, Accepts s (C j) :=
  ⟨decode_system C l h hl mem narrow,fun ⟨s,ok⟩ => encode_system C l h mem s ok⟩

theorem exact_iff : System C (41/16) (41/16) ↔ ∃ s, ∀ j, Accepts s (C j) :=
  narrow_iff C _ _ (by norm_num) ⟨le_rfl,le_rfl⟩ (by norm_num)

assert_kernel_only legs_iff
assert_kernel_only decode_system
assert_kernel_only encode_system
assert_kernel_only narrow_iff
assert_kernel_only exact_iff
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
