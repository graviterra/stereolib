import TetraStereo.Combinatorics.UniversalEnergyTopology
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.Separation.Regular

/-!
# Low-energy paths and compact separations

Use the topology of the allowed configuration space itself. A path
strictly below a threshold has compact image and hence a strict
margin. Conversely a connected component in a lower closed sublevel
lies inside a component of the open sublevel. Only the latter needs to
be path connected. For compact Hausdorff sublevels the separation has
a witness consisting of two disjoint compact pieces.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set

theorem split_iff {X : Type} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hc : IsCompact K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    y ∉ connectedComponentIn K x ↔
      ∃ A B : Set X, IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧ K = A ∪ B ∧
        x ∈ A ∧ y ∈ B := by
  constructor
  · intro hn
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hc
    have hy' : (⟨y,hy⟩ : K) ∉ connectedComponent (⟨x,hx⟩ : K) := by
      rw [connectedComponentIn_eq_image hx] at hn
      exact fun h => hn ⟨⟨y,hy⟩,h,rfl⟩
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at hy'
    obtain ⟨⟨S,hs,hsx⟩,hsy⟩ := not_forall.mp hy'
    refine ⟨Subtype.val '' S,Subtype.val '' Sᶜ,hs.isClosed.isCompact.image continuous_subtype_val,
      hs.compl.isClosed.isCompact.image continuous_subtype_val,?_,?_,
      ⟨⟨x,hx⟩,hsx,rfl⟩,⟨⟨y,hy⟩,hsy,rfl⟩⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
      have ev : v = u := Subtype.ext e
      exact hv (ev.symm ▸ hu)
    · rw [← image_union,union_compl_self,image_univ,Subtype.range_coe]
  · rintro ⟨A,B,hA,hB,hd,he,hxA,hyB⟩ h
    have cover : connectedComponentIn K x ⊆ A ∪ B :=
      (connectedComponentIn_subset K x).trans_eq he
    have disj : connectedComponentIn K x ∩ (A ∩ B) = ∅ := by
      rw [disjoint_iff_inter_eq_empty.mp hd,inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        isPreconnected_connectedComponentIn A B hA.isClosed hB.isClosed cover disj with ha|hb
    · exact Set.disjoint_left.mp hd (ha h) hyB
    exact Set.disjoint_left.mp hd hxA (hb (mem_connectedComponentIn hx))

variable {X : Type} [TopologicalSpace X] [LocPathConnectedSpace X]
  {E : X → ℝ} {x y : X} {c : ℝ}

/-- No local path-connectedness of the closed sublevels is needed. -/
theorem no_path_iff (he : Continuous E) (hx : E x < c) (hy : E y < c) :
    ¬ JoinedIn {z | E z < c} x y ↔
      ∀ d : ℝ, max (E x) (E y) < d → d < c →
        y ∉ connectedComponentIn {z | E z ≤ d} x := by
  constructor
  · intro hn d _ hd h
    let U := {z | E z < c}
    have ho : IsOpen U := isOpen_lt he continuous_const
    have hc : IsConnected (connectedComponentIn U x) :=
      isConnected_connectedComponentIn_iff.mpr hx
    have hp := ho.connectedComponentIn.isConnected_iff_isPathConnected.mp hc
    have hsub : {z | E z ≤ d} ⊆ U := fun _ hz => lt_of_le_of_lt hz hd
    have hy' := connectedComponentIn_mono x hsub h
    exact hn ((hp.joinedIn _ (mem_connectedComponentIn hx) _ hy').mono
      (connectedComponentIn_subset U x))
  · rintro h ⟨γ,hγ⟩
    have hx' : x ∈ range γ := ⟨0,γ.source⟩
    have hy' : y ∈ range γ := ⟨1,γ.target⟩
    obtain ⟨w,hw,hmax⟩ := (isCompact_range γ.continuous).exists_isMaxOn ⟨x,hx'⟩ he.continuousOn
    have hw' : E w < c := by
      obtain ⟨t,rfl⟩ := hw
      exact hγ t
    obtain ⟨d,hd,hdc⟩ := exists_between (max_lt (max_lt hx hy) hw')
    have hsub : range γ ⊆ {z | E z ≤ d} := fun _ hz =>
      (hmax hz).trans (lt_of_le_of_lt (le_max_right _ _) hd).le
    exact h d (lt_of_le_of_lt (le_max_left _ _) hd) hdc
      ((isPreconnected_range γ.continuous).subset_connectedComponentIn hx' hsub hy')

/-- In a compact Hausdorff configuration space, every intermediate
closed sublevel splits into compact pieces separating the endpoints. -/
theorem no_path_iff_split [T2Space X] [CompactSpace X] (he : Continuous E)
    (hx : E x < c) (hy : E y < c) :
    ¬ JoinedIn {z | E z < c} x y ↔
      ∀ d : ℝ, max (E x) (E y) < d → d < c →
        ∃ A B : Set X, IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧
          {z | E z ≤ d} = A ∪ B ∧ x ∈ A ∧ y ∈ B := by
  rw [no_path_iff he hx hy]
  apply forall_congr'
  intro d
  apply imp_congr_right
  intro hd
  apply imp_congr_right
  intro _
  exact split_iff (isClosed_le he continuous_const).isCompact
    ((le_max_left _ _).trans hd.le) ((le_max_right _ _).trans hd.le)

/-- The allowed set may carry its own topology as a subtype. Curves
and separating pieces in the statement still use ambient coordinates.
The energy need only be continuous on the allowed set. -/
theorem no_path_on_iff_split {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {K : Set Y} [LocPathConnectedSpace K] (hc : IsCompact K)
    {F : Y → ℝ} (he : ContinuousOn F K) {u v : Y} (hu : u ∈ K) (hv : v ∈ K)
    {b : ℝ} (hu' : F u < b) (hv' : F v < b) :
    ¬ JoinedIn {z | z ∈ K ∧ F z < b} u v ↔
      ∀ d : ℝ, max (F u) (F v) < d → d < b →
        ∃ A B : Set Y, IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧
          {z | z ∈ K ∧ F z ≤ d} = A ∪ B ∧ u ∈ A ∧ v ∈ B := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let u' : K := ⟨u,hu⟩
  let v' : K := ⟨v,hv⟩
  have image_set (P : Y → Prop) :
      Subtype.val '' {z : K | P z} = {z | z ∈ K ∧ P z} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,hw⟩
    · rintro ⟨hz,hp⟩
      exact ⟨⟨z,hz⟩,hp,rfl⟩
  have path := Topology.IsInducing.subtypeVal.joinedIn_image
    (F := {z : K | F z < b}) (x := u') (y := v') hu' hv'
  rw [image_set (fun z => F z < b)] at path
  rw [path,no_path_iff_split (E:=fun z : K => F z) (x:=u') (y:=v') (c:=b) he.restrict hu' hv']
  apply forall_congr'
  intro d
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨A,B,ha,hb,hd,hs,huA,hvB⟩
    refine ⟨Subtype.val '' A,Subtype.val '' B,ha.image continuous_subtype_val,
      hb.image continuous_subtype_val,?_,?_,⟨u',huA,rfl⟩,⟨v',hvB,rfl⟩⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
      exact Set.disjoint_left.mp hd hi ((show j = i from Subtype.ext e) ▸ hj)
    · rw [← image_union,← hs]
      exact (image_set (fun z => F z ≤ d)).symm
  · rintro ⟨A,B,ha,hb,hd,hs,huA,hvB⟩
    refine ⟨Subtype.val ⁻¹' A,Subtype.val ⁻¹' B,
      (ha.isClosed.preimage continuous_subtype_val).isCompact,
      (hb.isClosed.preimage continuous_subtype_val).isCompact,?_,?_,huA,hvB⟩
    · exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp hd hi hj
    · rw [← preimage_union,← hs]
      ext z
      exact ⟨fun h => ⟨z.property,h⟩,fun h => h.2⟩

assert_kernel_only no_path_on_iff_split
assert_kernel_only split_iff
assert_kernel_only no_path_iff
assert_kernel_only no_path_iff_split

end TetraStereo.Combinatorics.Universal.Energy
