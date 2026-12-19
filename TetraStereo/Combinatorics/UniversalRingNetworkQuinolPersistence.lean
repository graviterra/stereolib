import TetraStereo.Combinatorics.UniversalRingNetworkQuinolBand
import TetraStereo.Combinatorics.UniversalRingNetworkQuinolTilt
import TetraStereo.Combinatorics.UniversalRingNetworkQuinolPlane

/-!
# Every ambiguous contact panel occurs on asymmetric shapes

From any planar placement, either hydroxyl H can move by an arbitrarily
small amount. One complete shape then suffices, while the contact record
stays exactly the same even with noisy length readings.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

def tracks (p : Site → V) (d : Sample) :=
  ∀ e b, |d e b - distances (table p) e b| ≤ 10

theorem tracks_exact (p : Site → V) : tracks p (distances (table p)) := by
  intro e b
  simp

theorem buffer (p : Site → V) :
    ∀ᶠ q in 𝓝 p, ∀ d, tracks q d → Follows (table p) d := by
  have step : ∀ᶠ q in 𝓝 p, tracks p (distances (table q)) := by
    unfold tracks
    refine eventually_all.mpr fun e => eventually_all.mpr fun b => ?_
    have h : Continuous (fun q : Site → V =>
        |distances (table q) e b - distances (table p) e b|) := by
      unfold distances spanSq table
      fun_prop
    exact (h.continuousAt (x := p)).eventually
      (ge_mem_nhds (by simp : |distances (table p) e b - distances (table p) e b| < 10))
  filter_upwards [step] with q near d h e b
  exact (abs_sub_le _ (distances (table q) e b) _).trans
    ((add_le_add (h e b) (near e b)).trans (by norm_num))

def StableAt (p : Site → V) (E : Table Site) := ∀ d, tracks p d → record d = E

theorem persist {p : Site → V} {y : Arm} {l r : Bool} (s : Bool)
    (c : Circle y 0) (eq : T y 0 = table p) (u : Sector y l r) :
    ∃ᶠ q in 𝓝 p, InternalCoordinates q ∧ (∀ i, i ≠ (s,tail) → q i = p i) ∧
      q (s,tail) ≠ p (s,tail) ∧
      OrdinaryIdentifies Bond refPose (shape (table q)) ∧
      StableAt q (panel l r) ∧ ¬ JointIdentifies Bond refPose (shape (panel l r)) := by
  have base := ((intrinsic_planar p).mp ⟨_,c,eq⟩).1
  apply ((tilt base s).and_eventually (buffer p)).mono
  rintro q ⟨⟨a,b,d,t⟩,v⟩
  refine ⟨a,b,d,t,fun m h => sector_record c u ?_,
    panel_sharp.2.2.1 _ ⟨l,r,rfl⟩⟩
  rw [eq]
  exact v m h

theorem planar_sector {y : Arm} (c : Circle y 0) : ∃ l r, Sector y l r := by
  let f (e : Bool) := decide (50 ≤ y e)
  refine ⟨f false,f true,fun e => ?_⟩
  have eq : side (f false) (f true) e = f e := by cases e <;> rfl
  rw [eq]
  simp only [f,decide_eq_true_eq]
  have h := c e
  simp at h
  split
  · assumption
  nlinarith

theorem from_planar {p : Site → V} (s : Bool) (h : InternalCoordinates p) (a : Coplanar p) :
    let E := record (distances (table p))
    ¬ JointIdentifies Bond refPose (shape E) ∧
    ∃ᶠ q in 𝓝 p, InternalCoordinates q ∧ (∀ i, i ≠ (s,tail) → q i = p i) ∧
      q (s,tail) ≠ p (s,tail) ∧ OrdinaryIdentifies Bond refPose (shape (table q)) ∧
      StableAt q E := by
  obtain ⟨y,c,eq⟩ := (intrinsic_planar p).mpr ⟨h,a⟩
  obtain ⟨l,r,u⟩ := planar_sector c
  have z : record (distances (table p)) = panel l r := by
    apply sector_record c u
    rw [eq]
    exact (buffer p).self_of_nhds _ (tracks_exact p)
  dsimp only
  rw [z]
  refine ⟨panel_sharp.2.2.1 _ ⟨l,r,rfl⟩,(persist s c eq u).mono ?_⟩
  exact fun q m => ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1⟩

theorem each_panel (E : Table Site) (e : E ∈ Panels) :
    ∃ p, InternalCoordinates p ∧ Function.Injective p ∧
      OrdinaryIdentifies Bond refPose (shape (table p)) ∧ StableAt p E := by
  obtain ⟨l,r,rfl⟩ := e
  let y : Arm := fun i => if side l r i then amp else -amp
  have c : Circle y 0 := by
    intro i
    unfold y
    split <;> simp [amp_sq]
  have u : Sector y l r := by
    intro i
    unfold y
    have large : 50 ≤ amp := by nlinarith only [amp_sq,amp_pos]
    split <;> linarith
  obtain ⟨q,a,_,_,o,v,_⟩ := (persist (p := pose y 0) true c rfl u).exists
  obtain ⟨x,z,k,h⟩ := chemistry_iff.mp a
  have t : StableAt (pose x z) (panel l r) := by
    unfold StableAt tracks at v ⊢
    rwa [h] at v
  rw [h] at o
  exact ⟨_,internal_iff.mpr (local_geometry k),pose_injective x z,o,t⟩

assert_kernel_only tracks_exact
assert_kernel_only buffer
assert_kernel_only persist
assert_kernel_only planar_sector
assert_kernel_only from_planar
assert_kernel_only each_panel

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
