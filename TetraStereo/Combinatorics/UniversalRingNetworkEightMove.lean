import TetraStereo.Combinatorics.UniversalRingNetworkForkMove
import TetraStereo.Combinatorics.UniversalRingNetworkEight

/-! # Lift the two motions to the braced frame -/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

open Site
noncomputable section

private def extend (q : Fork.Site → V) : Site → V
  | a => q .a
  | b => q .b
  | c => q .c
  | d => q .d
  | u => q .u
  | v => q .v
  | r => base r
  | s => base s

private theorem near : Tendsto extend (𝓝 Fork.base) (𝓝 base) := by
  have ct : Continuous extend := by
    apply continuous_pi
    intro i
    cases i <;> simp only [extend] <;> fun_prop
  have eq : extend Fork.base = base := by funext i; cases i <;> rfl
  simpa only [eq] using ct.tendsto Fork.base

private theorem lift_move {q : Fork.Site → V} (h : Locked Fork.Bond Fork.base q)
    (f : ∀ i, i ≠ .u → i ≠ .v → q i = Fork.base i) : Locked Bond base (extend q) := by
  have core (i j : Site) (hi : i ≠ u ∧ i ≠ v) (hj : j ≠ u ∧ j ≠ v) :
      table (extend q) (i,j) = table base (i,j) := by
    have stay (l : Site) (hl : l ≠ u ∧ l ≠ v) : extend q l = base l := by
      cases l
      · exact f .a (by decide) (by decide)
      · exact f .b (by decide) (by decide)
      · exact f .c (by decide) (by decide)
      · exact f .d (by decide) (by decide)
      · exact (hl.1 rfl).elim
      · exact (hl.2 rfl).elim
      · rfl
      rfl
    simp only [table,stay i hi,stay j hj]
  intro i j bnd
  by_cases z : (i ≠ u ∧ i ≠ v) ∧ (j ≠ u ∧ j ≠ v)
  · exact core i j z.1 z.2
  cases i <;> cases j <;> simp [Bond,edge] at bnd z
  all_goals first
    | exact h .a .v rfl
    | exact h .b .v rfl
    | exact h .c .u rfl
    | exact h .d .u rfl
    | exact h .u .c rfl
    | exact h .u .d rfl
    | exact h .u .v rfl
    | exact h .v .a rfl
    | exact h .v .b rfl
    | exact h .v .u rfl

theorem move_u :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (u,a) ≠ table q (u,b) := by
  apply near.frequently
  exact Fork.swing_u.mono fun _ h => ⟨lift_move h.1 (fun i t _ => h.2.2 i t),h.2.1⟩

theorem move_v :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (v,c) ≠ table q (v,d) := by
  apply near.frequently
  exact Fork.swing_v.mono fun _ h => ⟨lift_move h.1 (fun i _ t => h.2.2 i t),h.2.1⟩

assert_kernel_only move_u
assert_kernel_only move_v

end

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
