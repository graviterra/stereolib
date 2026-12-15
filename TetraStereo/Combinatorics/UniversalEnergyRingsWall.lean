import TetraStereo.Combinatorics.UniversalEnergyRingsMotion

/-!
# Attainment in a translation-invariant ring problem

The feasible set may be unbounded under translation. Every competitor
can be moved to the slice where one carbon is at the origin, without
changing feasibility, energy or any feature. Compactness on that slice
therefore gives a genuine minimum in the full closed basin. The wall
keeps the minimizer off its boundary. The same argument applies to
the four-entry list even if the selected angle is degenerate.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Rings

open UniversalStereo HexagonCage Set Filter Topology

variable {I : Type}

def origin (a : I) : Chart I → I
  | none => a
  | some (i,_,_) => i

theorem entries_radial (atoms : List I) (full : ∀ i, i ∈ atoms)
    (chart : Chart I) (a i : I) :
    pairSquare i (origin a chart) ∈ entries atoms chart := by
  rcases chart with _|⟨u,v,w⟩
  · exact pairSquare_mem atoms full i a
  exact shape4_radial atoms full u v w i

theorem entries_invariant (atoms : List I) (full : ∀ i, i ∈ atoms)
    (chart : Chart I) : Shape.Invariant (entries atoms chart) := by
  intro y z m
  rcases chart with _|⟨a,b,c⟩
  · exact (shape_iff atoms full y z).mpr m
  exact (shape4_equal atoms full a b c y z).mpr (proper_sameFour m a b c)

private theorem shift (a : I) (y : Point I) : ∃ u : Point I,
    decode u a = 0 ∧ Proper (decode u) (decode y) := by
  refine ⟨encode (fun i => decode y i - decode y a),?_⟩
  rw [decode_encode]
  exact ⟨sub_self _,LinearIsometryEquiv.refl ℝ _,decode y a,fun _ _ _ => rfl,
    fun i => sub_add_cancel _ _⟩

variable {cs ts : List (Constraint I)} {p : Potential (UniversalStereo.Coord I)}

/-- A minimum on the whole basin via a compact slice. Only the slice
of the feasible basin needs to be closed. -/
theorem slice_attained (inv : Invariant cs p) (fs : List (Expr (UniversalStereo.Coord I)))
    (hf : Shape.Invariant fs) (a : I) (radial : ∀ i, pairSquare i a ∈ fs)
    (x : Point I) (r : ℝ) (ax : admissible cs p x) (hr : 0 ≤ r)
    (closed : IsClosed {y | admissible cs p y ∧ decode y a = 0 ∧ delta fs x y ≤ r}) :
    ∃ z, admissible cs p z ∧ decode z a = 0 ∧ delta fs x z ≤ r ∧
      ∀ y, admissible cs p y → delta fs x y ≤ r → p.val z ≤ p.val y := by
  let K := {y | admissible cs p y ∧ decode y a = 0 ∧ delta fs x y ≤ r}
  have hc : IsCompact K :=
    (compact_radials fs a radial x r).of_isClosed_subset closed fun _ h => h.2
  have move (y) (ay : admissible cs p y) (hy : delta fs x y ≤ r) :
      ∃ u ∈ K, p.val u = p.val y := by
    obtain ⟨u,zero,m⟩ := shift a y
    have au := (inv.hard u y m).mpr ay
    exact ⟨u,⟨au,zero,by rwa [hf.delta_eq x m]⟩,inv.value u y m au⟩
  obtain ⟨u,ku,_⟩ := move x ax (by rwa [delta_self])
  have cont : ContinuousOn p.val K := p.continuousOn_val.mono (fun _ h => h.1.2)
  obtain ⟨z,hz,best⟩ := hc.exists_isMinOn ⟨u,ku⟩ cont
  refine ⟨z,hz.1,hz.2.1,hz.2.2,fun y ay hy => ?_⟩
  obtain ⟨v,hv,eq⟩ := move y ay hy
  exact (best hv).trans_eq eq

theorem attained (inv : Invariant cs p) (fs : List (Expr (UniversalStereo.Coord I)))
    (hf : Shape.Invariant fs) (a : I) (radial : ∀ i, pairSquare i a ∈ fs)
    {x : Point I} {r rise : ℝ} (hrise : 0 ≤ rise)
    (wall : Wall (admissible cs p) (wanted ts) p.val (delta fs x) x r rise)
    (closed : IsClosed {y | admissible cs p y ∧ decode y a = 0 ∧ delta fs x y ≤ r}) :
    ∃ z, decode z a = 0 ∧ wanted ts z ∧ p.val z ≤ p.val x ∧
      IsLocalMinOn p.val {y | admissible cs p y} z ∧
      Wall (admissible cs p) (wanted ts) p.val (delta fs x) z r rise := by
  have hr := wall.inside
  rw [delta_self] at hr
  obtain ⟨z,az,zero,hz,best⟩ := slice_attained inv fs hf a radial x r wall.allowed hr.le closed
  have low := best x wall.allowed wall.inside.le
  have inside : delta fs x z < r := lt_of_le_of_ne hz (fun eq => by
    linarith only [wall.rim z az eq,hrise,low])
  refine ⟨z,zero,wall.safe z az inside,low,?_,az,inside,wall.safe,?_⟩
  · have hn := (isOpen_lt (continuous_delta fs x) (continuous_const (y := r))).mem_nhds inside
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with y hy ay
    exact best y ay (le_of_lt hy)
  intro y ay hy
  exact lt_of_le_of_lt (add_le_add_left low _) (wall.rim y ay hy)

section

variable [DecidableEq I] (atoms : List I) (cs ts : List (Constraint I))
  (p : Potential (UniversalStereo.Coord I)) (chart : Chart I)

theorem wall_iff (full : ∀ i, i ∈ atoms) (rise : ℚ) :
    (solveM atoms cs ts p chart (.wall rise)).out = true ↔
      ∃ x r, Wall (admissible cs p) (wanted ts) p.val
        (delta (entries atoms chart) x) x r rise := by
  rw [solveM_out,solve_iff _ _ _ _ _ _ full]
  constructor
  · rintro ⟨x,r,hr,ax,_,bound⟩
    exact ⟨x,r,ax,by simpa using hr,fun y ay => (bound y ay).1,fun y ay => (bound y ay).2⟩
  rintro ⟨x,r,w⟩
  exact ⟨x,r,by simpa using w.inside,w.allowed,w.safe x w.allowed w.inside,
    fun y ay => ⟨w.safe y ay,w.rim y ay⟩⟩

/-- A successful wall decision gives an actual target minimum and the
same strict escape rise measured from that minimum. A nonempty atom
type supplies a translation anchor. -/
theorem wall_attained (full : ∀ i, i ∈ atoms) (a : I) (inv : Invariant cs p)
    (closed : IsClosed {y | admissible cs p y}) {rise : ℚ} (hrise : 0 ≤ rise)
    (yes : (solveM atoms cs ts p chart (.wall rise)).out = true) :
    ∃ x r z, Wall (admissible cs p) (wanted ts) p.val (delta (entries atoms chart) x) x r rise ∧
      decode z (origin a chart) = 0 ∧ wanted ts z ∧ p.val z ≤ p.val x ∧
      IsLocalMinOn p.val {y | admissible cs p y} z ∧
      Wall (admissible cs p) (wanted ts) p.val (delta (entries atoms chart) x) z r rise := by
  obtain ⟨x,r,w⟩ := (wall_iff atoms cs ts p chart full rise).mp yes
  have hf := entries_invariant atoms full chart
  have hl := entries_radial atoms full chart a
  have hc := closed.inter ((closed_anchor (origin a chart)).inter
    (isClosed_le (continuous_delta (entries atoms chart) x) (continuous_const (y := r))))
  obtain ⟨z,hz⟩ := attained inv _ hf _ hl (by exact_mod_cast hrise) w hc
  exact ⟨x,r,z,w,hz⟩

end

assert_kernel_only entries_invariant
assert_kernel_only slice_attained
assert_kernel_only attained
assert_kernel_only wall_iff
assert_kernel_only wall_attained

end TetraStereo.Combinatorics.Universal.Energy.Rings
