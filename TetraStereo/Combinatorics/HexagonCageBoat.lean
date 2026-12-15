import TetraStereo.Combinatorics.HexagonCageCover
import TetraStereo.Combinatorics.HexagonFrameDecide
import TetraStereo.Combinatorics.HexagonHydrogenArms

/-!
# Recover a ring state directly from the saturated graph

The two carbon positions forced by the flagpole test become actual
vertices with three actual edges. Only nonbonded carbon pairs need a
strict gap above one for the graph inference.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonFrame HexagonHydrogen

variable {I : Type} {G : I → I → Prop} {p : I → V} {hands : List (Hand I)}
  {r : Ring I} {a b c : V} {H : V → V → Prop} {t : Plan I}

def ContactGraph (G : I → I → Prop) (p : I → V) :=
  ∀ i j, ‖p i - p j‖^2 = 1 → G i j

theorem Form.third (f : Form p r a b c true)
    (graph : ContactGraph G p) (h : Base (Set.range p) H) : Third G r := by
  let O := p r.x
  have tx : p r.x = point O a b c K.X := (ptX O a b c).symm
  have ta : p r.a = point O a b c K.A := f.A.trans (ptA O a b c).symm
  have tb : p r.b = point O a b c K.B := f.B.trans (ptB O a b c).symm
  have tu : p r.u = point O a b c K.U := f.U.trans (ptU O a b c).symm
  have tz : p r.z = point O a b c K.I := f.Z.trans (ptI O a b c).symm
  have tc : p r.c = point O a b c K.Ct := f.C.trans (ptCt O a b c).symm
  obtain ⟨⟨w,hw⟩,⟨y,hy⟩⟩ := row_force (O := O) f.tetra h row_flag
    ⟨_,tx⟩ ⟨_,ta⟩ ⟨_,tb⟩ ⟨_,tc⟩ ⟨_,tu⟩ ⟨_,tz⟩ (by norm_num) (by norm_num)
  have edge {i j : I} {v z : Code} (hi : p i = point O a b c v)
      (hj : p j = point O a b c z) (hg : HexagonHydrogen.sq (v-z) = 27) : G i j := by
    apply graph
    rw [hi,hj,sq_point f.tetra,hg]
    norm_num
  have ne {i j : I} {v z : Code} (hi : p i = point O a b c v)
      (hj : p j = point O a b c z) (hg : HexagonHydrogen.sq (v-z) ≠ 0) : i ≠ j :=
    fun e => distinct_points f.tetra O hg (hi.symm.trans ((congrArg p e).trans hj))
  exact ⟨w,y,edge tx hw (by decide),edge hw hy (by decide),edge tc hy (by decide),
    ne ta hw (by decide),ne tb hw (by decide),ne tu hy (by decide),ne tz hy (by decide),
    ne hy tx (by decide),ne tc hw (by decide)⟩

theorem boat_iff_third (m : Model G hands p) (s : ∀ {i j}, G i j → G j i)
    (h : Cycle G r) (f : Form p r a b c (boat p r)) (graph : ContactGraph G p)
    (base : Base (Set.range p) H) : boat p r = true ↔ Third G r := by
  refine ⟨fun hb => Form.third (hb ▸ f) graph base,m.third s h⟩

theorem Cover.cycle (c : Cover G t) (r : Ring I) (hr : r ∈ t.rings) : Cycle G r := by
  rcases List.mem_cons.mp hr with rfl|hr
  · exact (c.ready.legal t.first (by simp [Plan.links])).1
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  exact (c.ready.legal l hl).2.1

variable [Fintype I] [DecidableEq I] [DecidableRel G]

def forced (G : I → I → Prop) [DecidableRel G] (r : Ring I) : Bool := decide (Third G r)

theorem Cover.forced_bits (c : Cover G t) (m : Model G hands p)
    (graph : ContactGraph G p) (base : Base (Set.range p) H) :
    ∀ r ∈ t.rings, forced G r = boat p r := by
  intro r hr
  obtain ⟨a,b,d,f⟩ := c.local_form m r hr
  unfold forced
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (boat_iff_third m c.symm (c.cycle r hr) f graph base).symm

theorem Cover.single (c : Cover G t) (m : Model G hands p)
    (graph : ContactGraph G p) (base : Base (Set.range p) H) :
    ∃ f : Axes, ∃ o : V, p = pose f o (place t (forced G)) :=
  c.replay m (c.forced_bits m graph base)

assert_kernel_only boat_iff_third
assert_kernel_only Cover.single
end TetraStereo.Combinatorics.HexagonCage
