import TetraStereo.Engine.RingRelativeDonor

/-! # The signed spatial observable of a successful alkene report

The occurrence calculation chooses two senior ligands. The final descriptor
then uses only the sign of the inner product of their side normals about
the directed C=C axis. The bounds below exclude the default point on every
successful call. A nonzero product alone does not ensure reader success.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingAlkeneReportSign
open OneCenter RingAlkeneAuxiliary
open RingMonoalkeneReport.Exocyclic (cisArm?)
open private RingRelativeDonor.face_lookup from TetraStereo.Engine.RingRelativeDonor
open private RingAlkeneAuxiliary.lookup from TetraStereo.Engine.RingAlkeneAuxiliary
open private side? readPair? pairing? aligned from TetraStereo.Engine.RingMonoalkeneReport

def point (g : SpatialConfiguration) (id : Nat) : CartesianPoint3 :=
  (g.positions[id]?).getD ⟨0,0,0⟩

def D (g : SpatialConfiguration) (i j : Nat) (r : Report) : ℚ :=
  CartesianPoint3.rule3SideProduct (point g (min i j)) (point g (max i j))
    (point g r.left.senior) (point g r.right.senior)

/-- Recover the four-ray measurement on six sites from the oriented lookup used by
the two occurrence-dependent priorities. No choice of orientation is assumed. -/
theorem fromRaw_measure {m : RawMolecule} {g : SpatialConfiguration} {i j : Nat} {r : Report}
    (ok : fromRaw? m g i j = some r) :
    cisArm? (fun v => g.positions[v]?) (min i j) (max i j)
      r.left.senior r.left.junior r.right.senior r.right.junior = some (r.ez == .Z) := by
  simp only [fromRaw?,fromReadings?,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,l,_,s,_,c,hc,rfl⟩ := ok
  unfold RingAlkeneAuxiliary.lookup at hc
  have face := RingRelativeDonor.face_lookup (frames m) (fun v => g.positions[v]?)
    ⟨min i j,max i j,l.senior,l.junior,s.senior,s.junior⟩ c hc
  cases c <;> exact face

private theorem side_points {g : SpatialConfiguration} {p q a x : Nat} {v : ℚ}
    (hit : side? (fun i => g.positions[i]?) p q a x = some v) :
    (p < g.positions.length ∧ q < g.positions.length ∧
     a < g.positions.length ∧ x < g.positions.length) ∧
    CartesianPoint3.rule3SideProduct (point g p) (point g q) (point g a) (point g x) = v := by
  simp only [side?,List.mapM_cons,List.mapM_nil] at hit
  cases hp : g.positions[p]? with
  | none => simp [hp] at hit
  | some _ =>
    cases hq : g.positions[q]? with
    | none => simp [hp,hq] at hit
    | some _ =>
      cases ha : g.positions[a]? with
      | none => simp [hp,hq,ha] at hit
      | some _ =>
        cases hx : g.positions[x]? with
        | none => simp [hp,hq,ha,hx] at hit
        | some _ =>
          refine ⟨⟨(List.getElem?_eq_some_iff.mp hp).1,(List.getElem?_eq_some_iff.mp hq).1,
            (List.getElem?_eq_some_iff.mp ha).1,(List.getElem?_eq_some_iff.mp hx).1⟩,?_⟩
          simpa [point,hp,hq,ha,hx] using hit

private theorem pairing_sign {x t y w : ℚ} {c : Bool} (hit : pairing? x t y w = some c) :
    if c then 0 < x else x < 0 := by
  cases a : aligned x t y w <;> cases b : aligned t x w y <;>
    simp [pairing?,a,b] at hit
  · subst c
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at b
    exact b.1.1.2
  · subst c
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at a
    exact a.1.1.1

private theorem certificate {m : RawMolecule} {g : SpatialConfiguration} {i j : Nat} {r : Report}
    (ok : fromRaw? m g i j = some r) :
    (min i j < g.positions.length ∧ max i j < g.positions.length ∧
      r.left.senior < g.positions.length ∧ r.right.senior < g.positions.length) ∧
    (if r.ez = .Z then 0 < D g i j r else D g i j r < 0) := by
  have measured := fromRaw_measure ok
  simp only [cisArm?,readPair?,Option.bind_eq_bind,Option.bind_eq_some_iff] at measured
  obtain ⟨v,hv,_,_,_,_,_,_,hit⟩ := measured
  obtain ⟨bounds,hd⟩ := side_points hv
  refine ⟨bounds,?_⟩
  unfold D
  rw [hd]
  simpa only [beq_iff_eq] using pairing_sign hit

theorem fromRaw_bounds {m : RawMolecule} {g : SpatialConfiguration} {i j : Nat} {r : Report}
    (ok : fromRaw? m g i j = some r) :
    min i j < g.positions.length ∧ max i j < g.positions.length ∧
      r.left.senior < g.positions.length ∧ r.right.senior < g.positions.length :=
  (certificate ok).1

theorem fromRaw_sign {m : RawMolecule} {g : SpatialConfiguration} {i j : Nat} {r : Report}
    (ok : fromRaw? m g i j = some r) :
    if r.ez = .Z then 0 < D g i j r else D g i j r < 0 :=
  (certificate ok).2

end TetraStereo.Engine.RingAlkeneReportSign
assert_kernel_only TetraStereo.Engine.RingAlkeneReportSign.fromRaw_measure
assert_kernel_only TetraStereo.Engine.RingAlkeneReportSign.fromRaw_bounds
assert_kernel_only TetraStereo.Engine.RingAlkeneReportSign.fromRaw_sign
