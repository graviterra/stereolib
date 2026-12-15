import TetraStereo.Combinatorics.UniversalPlaneGraphData
import TetraStereo.Combinatorics.UniversalPlaneAssembly

/-!
# From ordinary 3SAT to a list of pairwise squared distances

The output asks only for an injective placement of a finite labelled
set in three-dimensional Euclidean space with the given measurements.
All unlisted distances are free. There are no geometric side predicates,
additional logical choices, or assumptions on the signs of the positions.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonStrip

variable {n m : ℕ} (C : Fin m → Clause n)

theorem placement_iff (p : Label (n+3*m) → V) (z : Fin m → V) :
    (∀ e ∈ links C, ‖Sum.elim p z e.1 - Sum.elim p z e.2.1‖^2 = (e.2.2:ℝ)) ↔
      (frame _).Reads p ∧ Wired C p ∧ Legs (41/16) (41/16) p z := by
  rw [links_all]
  simp only [anchorLink,wireLink,legLink,Frame.Reads,Wired,Legs,Sum.elim_inl,Sum.elim_inr,
    forall_and,Set.Icc_self,Set.mem_singleton_iff]
  norm_num

theorem links_iff : Embedded (links C) ↔ System C (41/16) (41/16) := by
  constructor
  · rintro ⟨q,inj,dist⟩
    let p := fun i => q (.inl i)
    let z := fun j => q (.inr j)
    have e : q = Sum.elim p z := by funext i; cases i <;> rfl
    rw [e] at inj dist
    exact ⟨p,z,inj,(placement_iff C p z).mp dist⟩
  rintro ⟨p,z,inj,h⟩
  exact ⟨_,inj,(placement_iff C p z).mpr h⟩

theorem embedded_iff : Embedded (links C) ↔ ∃ s, ∀ j, Accepts s (C j) :=
  (links_iff C).trans (exact_iff C)

def instance3 := links (fun j => (Three.expand C).get j)

theorem reduction3 : Three.Sat C ↔ Embedded (instance3 C) := by
  rw [Three.iff_nae,instance3,embedded_iff]
  apply exists_congr
  intro s
  constructor
  · exact fun h j => h _ (List.get_mem _ j)
  intro h c hc
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
  exact h j

theorem size3 :
    Fintype.card (Sites (n+m+1) (Three.expand C).length) = 5+2*n+16*m ∧
      (instance3 C).length = 15+6*n+54*m := by
  constructor
  · rw [sites_card,Three.size]
    ring
  rw [instance3,links_length,Three.size]
  ring

theorem bounded3 (e) (he : e ∈ instance3 C) :
    ∃ d : ℕ, d ≤ 16*((n+7*m+2)^2+2) ∧ 16*e.2.2 = (d:ℚ) := by
  obtain ⟨d,b,eq⟩ := links_bounded _ _ he
  have h : n+m+1+3*(Three.expand C).length+1 = n+7*m+2 := by rw [Three.size]; omega
  rw [h] at b
  exact ⟨d,b,eq⟩

assert_kernel_only placement_iff
assert_kernel_only links_iff
assert_kernel_only embedded_iff
assert_kernel_only reduction3
assert_kernel_only size3
assert_kernel_only bounded3

end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
