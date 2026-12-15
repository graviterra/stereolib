import TetraStereo.Combinatorics.UniversalShapeCompact

/-!
# Shape balls give exactly the proper-motion invariant neighbourhoods

A coordinate neighbourhood with an invariant property transports to every
point of the same orbit. Anchor one atom and remove the interior where
the property holds from a compact closed shape ball. If anything remains
it has a strictly positive least shape distance. This gives the converse
to the implication supplied by continuity alone.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open Universal Universal.Energy HexagonStrip HexagonCage Set Filter Topology

variable {I : Type}

theorem continuous_decode_at (i : I) : Continuous (fun y : Coord I → ℝ => decode y i) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun k => continuous_apply (i,k))

theorem delta_shape_motion (atoms : List I) (full : ∀ i, i ∈ atoms) (x : Coord I → ℝ)
    {y z : Coord I → ℝ} (m : Proper (decode y) (decode z)) :
    delta (shape atoms) x y = delta (shape atoms) x z := by
  have e := List.map_inj_left.mp ((shape_iff atoms full y z).mpr m)
  unfold delta
  apply congrArg List.sum
  rw [List.map_inj_left]
  intro d hd
  rw [e d hd]

private theorem orbit_eventually {P : (Coord I → ℝ) → Prop}
    (stable : ∀ y z, Proper (decode y) (decode z) → P y → P z)
    {x z : Coord I → ℝ} (m : Proper (decode x) (decode z)) (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ y in 𝓝 z, P y := by
  obtain ⟨R,b,proper,eq⟩ := m
  let back : (Coord I → ℝ) → (Coord I → ℝ) :=
    fun y => encode fun i => R.symm (decode y i - b)
  have cont : Continuous back := by
    apply continuous_pi
    rintro ⟨i,k⟩
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp
      (R.symm.continuous.comp ((continuous_decode_at i).sub continuous_const))
  have bz : back z = x := by
    funext c
    change R.symm (decode z c.1 - b) c.2 = x c
    rw [← eq,add_sub_cancel_right,R.symm_apply_apply]
    rfl
  have tend : Tendsto back (𝓝 z) (𝓝 x) := by
    simpa only [bz] using cont.tendsto z
  filter_upwards [tend.eventually h] with y hy
  refine stable (back y) y ?_ hy
  rw [show back y = encode (fun i => R.symm (decode y i - b)) from rfl,decode_encode]
  exact ⟨R,b,proper,fun i => by rw [R.apply_symm_apply,sub_add_cancel]⟩

private theorem anchor_radius (atoms : List I) (full : ∀ i, i ∈ atoms) (a : I)
    (x : Coord I → ℝ) {P : (Coord I → ℝ) → Prop}
    (stable : ∀ y z, Proper (decode y) (decode z) → P y → P z)
    (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ r > 0, ∀ y, delta (shape atoms) x y < r → decode y a = 0 → P y := by
  let d := delta (shape atoms) x
  let K := {y | decode y a = 0 ∧ d y ≤ 1} \ interior {y | P y}
  have compact : IsCompact K := (compact_shape atoms full a x 1).diff isOpen_interior
  by_contra! bad
  have outside (y) (z : decode y a = 0) (lo : d y ≤ 1) (no : ¬ P y) : y ∈ K :=
    ⟨⟨z,lo⟩,fun hi => no (interior_subset hi)⟩
  obtain ⟨y,ly,ay,ny⟩ := bad 1 one_pos
  obtain ⟨z,hz,best⟩ := compact.exists_isMinOn ⟨y,outside y ay ly.le ny⟩
    (continuous_delta (shape atoms) x).continuousOn
  have pos : 0 < d z := by
    apply lt_of_le_of_ne (delta_nonneg _ _ _)
    intro zero
    have motion := (delta_shape_zero atoms full x z).mp zero.symm
    exact hz.2 (mem_interior_iff_mem_nhds.mpr (orbit_eventually stable motion h))
  obtain ⟨u,lu,au,nu⟩ := bad (d z) pos
  exact (best (outside u au (lu.le.trans hz.1.2) nu)).not_gt lu

theorem shape_nhds_iff (atoms : List I) (full : ∀ i, i ∈ atoms) (x : Coord I → ℝ)
    {P : (Coord I → ℝ) → Prop} (stable : ∀ y z, Proper (decode y) (decode z) → P y → P z) :
    (∀ᶠ y in 𝓝 x, P y) ↔ ∃ r > 0, ∀ y, delta (shape atoms) x y < r → P y := by
  constructor
  · intro h
    cases atoms with
    | nil =>
      refine ⟨1,one_pos,fun y _ => ?_⟩
      have eq : y = x := funext fun c => (List.not_mem_nil (full c.1)).elim
      rw [eq]
      exact h.self_of_nhds
    | cons a tail =>
      obtain ⟨r,hr,near⟩ := anchor_radius _ full a x stable h
      refine ⟨r,hr,fun y hy => ?_⟩
      let u := encode fun i => decode y i - decode y a
      have du : decode u = fun i => decode y i - decode y a := decode_encode _
      have m : Proper (decode u) (decode y) := by
        rw [du]
        exact ⟨LinearIsometryEquiv.refl ℝ V,decode y a,fun _ _ _ => rfl,
          fun i => sub_add_cancel _ _⟩
      exact stable u y m (near u (by rwa [delta_shape_motion _ full x m]) (by rw [du]; exact sub_self _))
  rintro ⟨r,hr,near⟩
  have o := isOpen_lt (continuous_delta (shape atoms) x) (continuous_const (y := r))
  have e : {y | delta (shape atoms) x y < r} ∈ 𝓝 x := o.mem_nhds (by
    change delta (shape atoms) x x < r
    rwa [delta_self])
  filter_upwards [e] with y hy
  exact near y hy

assert_kernel_only delta_shape_motion
assert_kernel_only shape_nhds_iff

end TetraStereo.Combinatorics.UniversalStereo
