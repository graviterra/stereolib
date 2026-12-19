import TetraStereo.Combinatorics.UniversalRingNetworkGridGroup
import TetraStereo.Combinatorics.UniversalRingNetworkGridLock
import TetraStereo.Combinatorics.UniversalRingNetworkDecide

/-! # Ordinary readings cannot distinguish the two markings -/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Grid
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

open Site
variable {E : Table Site} {X : Set (Table Site)}

private theorem shadow (e : E ∈ family Bond (table base)) {g : Perm Site}
    (h : g ∈ stabilizer (ink false) (table base)) :
    ∃ k ∈ stabilizer (ink true) (table base), relabel g E = relabel k E := by
  have id : (1 : Perm Site) ∈ stabilizer (ink true) (table base) := Subgroup.one_mem _
  have both := (coloured AB).mpr (Or.inr rfl)
  have x : A * AB⁻¹ = B := by ext i; cases i <;> rfl
  have y : B * AB⁻¹ = A := by ext i; cases i <;> rfl
  rcases (plain g).mp h with rfl|rfl|rfl|rfl
  · exact ⟨1,id,rfl⟩
  · rcases unavoidable e with l|r
    · exact ⟨1,id,(relabel_iff _ _).mpr l⟩
    exact ⟨AB,both,match_iff.mpr (x.symm ▸ r)⟩
  · rcases unavoidable e with l|r
    · exact ⟨AB,both,match_iff.mpr (y.symm ▸ l)⟩
    exact ⟨1,id,(relabel_iff _ _).mpr r⟩
  exact ⟨AB,both,rfl⟩

theorem indistinguishable (sub : X ⊆ family Bond (table base)) :
    concordant X (orbit (ink false)) (orbit (ink true)) := by
  intro E e F f
  rw [orbit_faithful,orbit_faithful]
  have lift {m : Marking Site} {g : Perm Site} (h : Allowed m g) (eq : relabel g E = F) :
      g ∈ stabilizer m (table base) :=
    ⟨h,(reflects (sub e).1 g).mp (eq.symm ▸ (sub f).1)⟩
  constructor
  · rintro ⟨g,h,eq⟩
    obtain ⟨k,hk,t⟩ := shadow (sub e) (lift h eq)
    exact ⟨k,hk.1,t.symm.trans eq⟩
  rintro ⟨g,h,eq⟩
  exact ⟨g,((plain g).mpr (four (lift h eq).2)).1,eq⟩

theorem different : stabilizer (ink false) (table base) ≠ stabilizer (ink true) (table base) := by
  intro h
  have z := (plain A).mpr (.inr (.inl rfl))
  rw [h,coloured] at z
  rcases z with e|e
  · exact absurd (Equiv.congr_fun e a) (by decide)
  exact absurd (Equiv.congr_fun e c) (by decide)

theorem ordinary_fails (sub : X ⊆ family Bond (table base)) :
    ¬ OrdinaryIdentifies Bond base X :=
  fun t => different (t _ _ (ink_marks false) (ink_marks true) (indistinguishable sub))

assert_kernel_only indistinguishable
assert_kernel_only different
assert_kernel_only ordinary_fails

end TetraStereo.Combinatorics.RingBoundary.Network.Grid
