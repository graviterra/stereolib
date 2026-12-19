import TetraStereo.Combinatorics.UniversalRingNetworkSensorArc

/-!
# Punctured lines preserving a locally stable observation

The same straight line in parameter space breaks all designated
permutations for *every* sufficiently small nonzero time. The sensor
is arbitrary, with local constancy at the starting point only.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic
open HexagonStrip Filter Topology Set Equiv Flex
noncomputable section

variable {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {F : X → Table I} {S : Set (Perm I)} {x : X}

/-- Existence of one good line, existence of an open dense collection
of good directions, and separate witnesses on this branch all agree. -/
theorem Chart.direction_iff (h : Chart U F) (fin : S.Finite) (u : x ∈ U) :
    ((directions U F S x).Nonempty ↔
      ∀ g ∈ S, ∃ z ∈ U, g ∉ mask (F z)) ∧
    ((IsOpen (directions U F S x) ∧ Dense (directions U F S x)) ↔
      ∀ g ∈ S, ∃ z ∈ U, g ∉ mask (F z)) := by
  have one : (directions U F S x).Nonempty → ∀ g ∈ S, ∃ z ∈ U, g ∉ mask (F z) := by
    rintro ⟨v,e⟩ g a
    change ∀ᶠ t in 𝓝[≠] (0:ℝ), x + t • v ∈ avoid U F S at e
    obtain ⟨t,y,b⟩ := e.exists
    exact ⟨_,y,b g a⟩
  exact ⟨⟨one,fun b => (h.directions_dense fin u b).nonempty⟩,
    ⟨fun a => one a.2.nonempty,fun b => ⟨h.directions_open fin u,h.directions_dense fin u b⟩⟩⟩

/-- The endpoint may be requested in any neighbourhood of the start.
The observation condition can include a prescribed error margin. -/
theorem Chart.arc_iff (h : Chart U F) (fin : S.Finite) (u : x ∈ U)
    {P : X → Prop} (stable : ∀ᶠ z in 𝓝 x, P z) {W : Set X} (window : W ∈ 𝓝 x) :
    (∃ y ∈ U ∩ W, ∀ᶠ t in 𝓝[≠] (0:ℝ),
      x + t • (y-x) ∈ avoid U F S ∧ P (x + t • (y-x))) ↔
      ∀ g ∈ S, ∃ z ∈ U, g ∉ mask (F z) := by
  constructor
  · rintro ⟨y,_,path⟩
    exact (h.direction_iff fin u).1.mp ⟨y-x,path.mono fun _ a => a.1⟩
  intro b
  have ct : Tendsto (fun v => x + v) (𝓝 (0:X)) (𝓝 x) := by
    simpa using (continuous_const.add continuous_id' : Continuous (fun v => x + v)).tendsto 0
  have near := ct (inter_mem (h.region.mem_nhds u) window)
  obtain ⟨v,d,m⟩ := (h.directions_dense fin u b).inter_nhds_nonempty near
  refine ⟨x+v,m,?_⟩
  rw [add_sub_cancel_left]
  exact Eventually.and d ((line_tends x v).eventually stable)

theorem fixed_length_arc_iff {bond : I → I → Prop} {p : I → V} {q : X → I → V}
    (op : IsOpen U) (conn : IsPreconnected U)
    (coords : ∀ i k, AnalyticOnNhd ℝ (fun z => q z i k) U)
    (locked : ∀ z ∈ U, Locked bond p (q z)) (inj : ∀ z ∈ U, Function.Injective (q z))
    {K : Set (Perm I)} (fin : K.Finite) (u : x ∈ U)
    {Y : Type} (read : (I → V) → Y)
    (stable : ∀ᶠ z in 𝓝 x, read (q z) = read (q x)) :
    (∃ y ∈ U, ∀ᶠ t in 𝓝[≠] (0:ℝ), let z := x + t • (y-x); z ∈ U ∧ Locked bond p (q z) ∧ Function.Injective (q z) ∧
      read (q z) = read (q x) ∧ ∀ g ∈ K, g ≠ 1 → ¬ Preserved (table (q z)) g) ↔
    ∀ g ∈ K, g ≠ 1 → ∃ z ∈ U, ¬ Preserved (table (q z)) g := by
  constructor
  · rintro ⟨y,_,path⟩ g a n
    obtain ⟨t,w,_,_,_,b⟩ := path.exists
    exact ⟨_,w,b g a n⟩
  intro b
  have split : ∀ g ∈ K \ {1}, ∃ z ∈ U, g ∉ mask (table (q z)) :=
    fun g a => b g a.1 a.2
  obtain ⟨y,w,path⟩ := ((cartesian op conn coords).arc_iff fin.diff u stable
    (op.mem_nhds u)).mpr split
  refine ⟨y,w.1,path.mono ?_⟩
  rintro t ⟨⟨a,s⟩,m⟩
  exact ⟨a,locked _ a,inj _ a,m,fun g k n => s g ⟨k,n⟩⟩

assert_kernel_only Chart.direction_iff
assert_kernel_only Chart.arc_iff
assert_kernel_only fixed_length_arc_iff

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic

