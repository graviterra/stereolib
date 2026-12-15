import TetraStereo.Combinatorics.UniversalEnergyMinimax
import TetraStereo.Combinatorics.UniversalEnergyOffset

/-!
# Communication heights on a common domain

The peak energy along an optimal route includes both endpoint energies.
The rise above one endpoint can be directional. Keep these two notions
separate when comparing energy surfaces.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
variable {α : Type} [Fintype α] [DecidableEq α] {D : Formula α} {p q : Potential α}
  {u v w : α → ℝ} {a b c ε : ℝ} (xs : List α) (full : ∀ i, i ∈ xs)
include full

theorem barrier_self (hc : IsCompact (below D p a)) (hu : u ∈ below D p a) :
    barrier D p u u = p.val u := by
  have h := minimax xs full hc (JoinedIn.refl hu)
  exact le_antisymm (h.2 (JoinedIn.refl ⟨hu.1,le_rfl⟩)) (JoinedIn.source_mem h.1).2

theorem barrier_comm (hc : IsCompact (below D p a)) (h : JoinedIn (below D p a) u v) :
    barrier D p u v = barrier D p v u := by
  have m := minimax xs full hc h
  have n := minimax xs full hc h.symm
  exact le_antisymm (m.2 (JoinedIn.symm n.1)) (n.2 (JoinedIn.symm m.1))

theorem barrier_triangle (hc : IsCompact (below D p a))
    (h : JoinedIn (below D p a) u v) (k : JoinedIn (below D p a) v w) :
    barrier D p u w ≤ max (barrier D p u v) (barrier D p v w) := by
  rw [← barrier_iff xs full hc (h.trans k)]
  exact ((barrier_iff xs full hc h _).mpr (le_max_left _ _)).trans
    ((barrier_iff xs full hc k _).mpr (le_max_right _ _))

/-- To bound the peak difference it suffices to compare each potential
on the other's optimal sublevel. In particular no global calibration
claim follows from a fit on a finite list of unrelated geometries. -/
theorem barrier_difference (hp : IsCompact (below D p a))
    (hq : IsCompact (below D q b)) (pu : JoinedIn (below D p a) u v)
    (qu : JoinedIn (below D q b) u v)
    (forward : ∀ z ∈ below D p (barrier D p u v), q.Defined z ∧ q.val z ≤ p.val z + c + ε)
    (back : ∀ z ∈ below D q (barrier D q u v), p.Defined z ∧ p.val z + c ≤ q.val z + ε) :
    |barrier D q u v - (barrier D p u v + c)| ≤ ε := by
  have m := minimax xs full hp pu
  have n := minimax xs full hq qu
  have up : barrier D q u v ≤ barrier D p u v + c + ε := by
    apply n.2
    refine JoinedIn.mono m.1 ?_
    intro z hz
    obtain ⟨hd,le⟩ := forward z hz
    exact ⟨⟨hz.1.1,hd⟩,le.trans (by linarith only [hz.2])⟩
  have lo : barrier D p u v ≤ barrier D q u v + ε - c := by
    apply m.2
    refine JoinedIn.mono n.1 ?_
    intro z hz
    obtain ⟨hd,le⟩ := back z hz
    exact ⟨⟨hz.1.1,hd⟩,by linarith only [le,hz.2]⟩
  exact abs_le.mpr ⟨by linarith only [lo],by linarith only [up]⟩

theorem rise_difference (hp : IsCompact (below D p a))
    (hq : IsCompact (below D q b)) (pu : JoinedIn (below D p a) u v)
    (qu : JoinedIn (below D q b) u v)
    (same : region D p = region D q)
    (fit : Offset.Fits (below D p (barrier D p u v) ∪ below D q (barrier D q u v))
      p.val q.val c ε) :
    |(barrier D q u v - q.val u) - (barrier D p u v - p.val u)| ≤ 2*ε := by
  have m := minimax xs full hp pu
  have h := barrier_difference xs full hp hq pu qu (c := c) (ε := ε)
    (fun z hz => ⟨(show z ∈ region D q from same ▸ hz.1).2,by
      linarith only [(abs_le.mp (fit z (Or.inl hz))).2]⟩)
    (fun z hz => ⟨(show z ∈ region D p from same.symm ▸ hz.1).2,by
      linarith only [(abs_le.mp (fit z (Or.inr hz))).1]⟩)
  have k := abs_le.mp (fit u (Or.inl (JoinedIn.source_mem m.1)))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,k.2],by linarith only [(abs_le.mp h).2,k.1]⟩

assert_kernel_only barrier_self
assert_kernel_only barrier_triangle
assert_kernel_only barrier_comm
assert_kernel_only barrier_difference
assert_kernel_only rise_difference
end TetraStereo.Combinatorics.Universal.Energy
