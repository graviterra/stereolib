import TetraStereo.Combinatorics.UniversalRingNetworkQuinolExchange
import TetraStereo.Combinatorics.UniversalRingNetworkQuinolReadout

/-!
# The two-shape effect on open sets of contact observations

The only observed positions are the four H···H contacts from each
hydroxyl to the two neighbouring aromatic H sites at its own end.
A contact panel uses zeros outside the four positions. Its entries
are indicators, never asserted to be a Euclidean distance matrix.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

def side (l r e : Bool) := if e then r else l

def hit (l r : Bool) : Site → Site → Bool
  | (e,tail),(f,ringH b) => e == f && b == side l r e
  | _,_ => false

def panel (l r : Bool) : Table Site := fun ij => if hit l r ij.1 ij.2 then 1 else 0

def Panels : Set (Table Site) := {E | ∃ l r, E = panel l r}

theorem panel_shifts (l r : Bool) :
    relabel A (panel l r) = panel (!l) (!r) ∧
    relabel B (panel l r) = panel r l ∧ relabel AB (panel l r) = panel (!r) (!l) := by
  have q : ∀ u v i j, hit u v (A i) (A j) = hit (!u) (!v) i j ∧
      hit u v (B i) (B j) = hit v u i j ∧
      hit u v (AB i) (AB j) = hit (!v) (!u) i j := by decide
  refine ⟨?_,?_,?_⟩ <;> funext ⟨i,j⟩ <;>
    simp only [panel,relabel,(q l r i j).1,(q l r i j).2.1,(q l r i j).2.2]

theorem panel_closed : Closed Panels := by
  rintro _ ⟨l,r,rfl⟩ g k
  rcases (candidates_iff _).mp k with rfl|rfl|rfl|rfl
  · exact ⟨l,r,rfl⟩
  · exact ⟨_,_,(panel_shifts l r).1⟩
  · exact ⟨_,_,(panel_shifts l r).2.1⟩
  exact ⟨_,_,(panel_shifts l r).2.2⟩

theorem panel_sides (l r : Bool) :
    (SameSide (panel l r) ↔ l = r) ∧ (Opposite (panel l r) ↔ l ≠ r) := by
  have e : B ∈ mask (panel l r) ↔ l = r := by
    change Preserved _ _ ↔ _
    rw [← relabel_iff,(panel_shifts l r).2.1]
    constructor
    · intro h
      have u := congrFun h probe
      cases l <;> cases r <;> first | decide | norm_num [panel,probe,hit,side] at u
    rintro rfl
    rfl
  have f : AB ∈ mask (panel l r) ↔ l ≠ r := by
    change Preserved _ _ ↔ _
    rw [← relabel_iff,(panel_shifts l r).2.2]
    constructor
    · intro h
      have u := congrFun h probe
      cases l <;> cases r <;> first | decide | norm_num [panel,probe,hit,side] at u
    intro n
    cases l <;> cases r <;> first | rfl | contradiction
  simp [SameSide,Opposite,e,f]

theorem panel_sharp :
    concordant Panels (orbit (ink false)) (orbit (ink true)) ∧
    ¬ OrdinaryIdentifies Bond refPose Panels ∧
    (∀ E ∈ Panels, ¬ JointIdentifies Bond refPose (shape E)) ∧
    JointIdentifies Bond refPose Panels := by
  have u : ∀ E ∈ Panels, SameSide E ∨ Opposite E := by
    rintro _ ⟨l,r,rfl⟩
    rw [(panel_sides l r).1,(panel_sides l r).2]
    exact em _
  obtain ⟨a,b,c,d⟩ := exchange_window panel_closed u
  exact ⟨a,b,c,d.mpr ⟨⟨_,⟨true,true,rfl⟩,(panel_sides _ _).1.mpr rfl⟩,
    ⟨_,⟨false,true,rfl⟩,(panel_sides _ _).2.mpr (by decide)⟩⟩⟩

/-- Four measured lengths in hundredths of an ångström. -/
abbrev Sample := Bool → Bool → ℝ

def record (d : Sample) : Table Site
  | ((e,tail),(f,ringH b)) => if e == f && short (d e b) then 1 else 0
  | _ => 0

theorem record_panel {d : Sample} {l r : Bool}
    (h : ∀ e b, short (d e b) = (b == side l r e)) :
    record d = panel l r := by
  funext ⟨⟨i,x⟩,⟨j,y⟩⟩
  cases x <;> cases y <;> simp only [record,panel,hit,h,Bool.false_eq_true,if_false]

assert_kernel_only panel_shifts
assert_kernel_only panel_closed
assert_kernel_only panel_sides
assert_kernel_only panel_sharp
assert_kernel_only record_panel

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
