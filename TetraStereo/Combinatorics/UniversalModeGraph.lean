import TetraStereo.Combinatorics.UniversalModeMeter

/-! # Arbitrary finite incidence graphs on cyclically indexed sites

There is no restriction on how cycles share vertices or edges. The graph
says which segments must be drawn. Only the measurements use cyclic
averages. Include singleton vertices so isolated sites cannot lie inside
a segment. Duplicate or oppositely directed copies denote the same edge.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip HexagonCage.Runtime Universal.Flip.Fan UniversalStereo
open scoped InnerProductSpace
variable {n : ℕ} [NeZero n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Link (I : Type) := I × I
def cellsOf (edges : List (Link (Fin n))) :=
  (List.finRange n).map (fun i => (i,i)) ++ edges

def separate {I : Type} (e f : Link I) :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def drawing (edges : List (Link (Fin n))) (p : Fin n → E) :=
  (∀ e ∈ edges, e.1 ≠ e.2) ∧ Function.Injective p ∧
    ∀ e ∈ cellsOf edges, ∀ f ∈ cellsOf edges, separate e f →
      apart p (e.1,e.2,f.1,f.2)

def GraphFits (d : Fin n → ℚ) (edges : List (Link (Fin n))) :=
  ∃ y : Fin n → V, profile y = (fun j => (d j : ℝ)) ∧ drawing edges y

def LegalGraph (d : Fin n → ℚ) (edges : List (Link (Fin n))) :=
  (∀ e ∈ edges, e.1 ≠ e.2) ∧ ∀ e ∈ cellsOf edges, ∀ f ∈ cellsOf edges, separate e f →
    Atlas.separatedQ (cyclic d) e.1 e.2 f.1 f.2 = true

omit [NeZero n] in
theorem NoNew.drawing {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : Fin n → E} {y : Fin n → F} (h : NoNew p y) {edges : List (Link (Fin n))}
    (ok : Mode.drawing edges p) : Mode.drawing edges y :=
  ⟨ok.1,h.injective ok.2.1,fun e he f hf sep => h.segments (ok.2.2 e he f hf sep)⟩

theorem graph_iff (d : Fin n → ℚ) (edges : List (Link (Fin n))) :
    GraphFits d edges ↔ ((d 0 = 0 ∧ (psdM (anchored d)).out = true) ∧ Pos d) ∧
      LegalGraph d edges := by
  constructor
  · rintro ⟨p,eq,ok⟩
    have h := lift_table p
    rw [eq] at h
    have tab : ∀ i j, ‖lift p i - lift p j‖^2 = (cyclic d i j : ℝ) := h
    have clean := (lift_safe p).drawing ok
    refine ⟨⟨psd_of_table h,(injective_iff h).mp clean.2.1⟩,ok.1,fun e he f hf sep => ?_⟩
    exact (separatedQ_iff tab ..).mpr (clean.2.2 e he f hf sep)
  rintro ⟨⟨⟨z,v⟩,pos⟩,loops,dis⟩
  obtain ⟨x,h⟩ := table_of_psd z v
  obtain ⟨y,e,g⟩ := flatten x
  have tab : ∀ i j, ‖x i - x j‖^2 = (cyclic d i j : ℝ) := h
  refine ⟨y,e.trans (profile_of_table h),g.drawing
    ⟨loops,(injective_iff h).mpr pos,fun a ha b hb sep => ?_⟩⟩
  exact (separatedQ_iff tab ..).mp (dis a ha b hb sep)

def linksM (edges : List (Link (Fin n))) : Meter (List (Link (Fin n))) :=
  (tipIndicesM n).next fun xs =>
    (emit xs fun i => unitOp (i,i)).next fun vs => ⟨vs ++ edges,vs.length + 1⟩

def touches (e f : Link (Fin n)) : Meter Bool :=
  ((unitOp (decide (e.1 = f.1))).or (unitOp (decide (e.1 = f.2)))).or
    ((unitOp (decide (e.2 = f.1))).or (unitOp (decide (e.2 = f.2))))

def inspectM (D : QGram n) (edges : List (Link (Fin n))) : Meter Bool :=
  (forAll edges fun e => unitOp (decide (e.1 ≠ e.2))).and
    ((linksM edges).next fun xs => forAll xs fun e => forAll xs fun f =>
      (touches e f).or (Atlas.separatedM D e.1 e.2 f.1 f.2))

def graphM (d : Fin n → ℚ) (edges : List (Link (Fin n))) : Meter Bool :=
  (cycleM d).next fun t => (fitM d (lookup t)).and (inspectM (lookup t) edges)

omit [NeZero n] in
theorem linksM_out (edges : List (Link (Fin n))) : (linksM edges).out = cellsOf edges := by
  simp only [linksM,Meter.next,emit,unitOp,tipIndicesM_out,cellsOf]

omit [NeZero n] in
theorem touches_iff (e f : Link (Fin n)) : (touches e f).out = true ↔ ¬ separate e f := by
  simp only [touches,Meter.or,Meter.both,unitOp,Bool.or_eq_true,decide_eq_true_eq,separate]
  tauto

omit [NeZero n] in
theorem inspectM_iff (d : Fin n → ℚ) (edges : List (Link (Fin n))) :
    (inspectM (cyclic d) edges).out = true ↔ LegalGraph d edges := by
  simp only [inspectM,Meter.and,Meter.both,Meter.next,unitOp,linksM_out,forAll,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,Meter.or,Bool.or_eq_true,touches_iff,Atlas.separatedM_out,
    LegalGraph,or_iff_not_imp_left,not_not]

theorem graphM_iff (d : Fin n → ℚ) (edges : List (Link (Fin n))) :
    (graphM d edges).out = true ↔ GraphFits d edges := by
  simp only [graphM,Meter.next,Meter.and,Meter.both,cycleM_out,Bool.and_eq_true,fitM_iff,
    inspectM_iff,graph_iff]

def graphCost (k m : ℕ) := 3*k^3 + 10*k^2 + 23*k + 2*m + 20 + loop (k+m) (loop (k+m) 2051)

theorem graphM_steps (d : Fin n → ℚ) (edges : List (Link (Fin n))) :
    (graphM d edges).steps = graphCost n edges.length := by
  simp only [graphM,Meter.next,Meter.and,Meter.both,cycleM_steps,fitM_steps,forAll,
    inspectM,linksM,tipIndicesM_steps,tipIndicesM_out,emit,unitOp,List.length_map,
    List.length_append,List.length_finRange,touches,Meter.or,
    Atlas.separatedM_steps,cells_const,loop,fitCost,graphCost]
  ring

assert_kernel_only NoNew.drawing
assert_kernel_only graph_iff
assert_kernel_only linksM_out
assert_kernel_only touches_iff
assert_kernel_only inspectM_iff
assert_kernel_only graphM_iff
assert_kernel_only graphM_steps

#guard (graphM ![0,1,2,1] [(0,1),(1,2),(2,3),(3,0)]).out
#guard !(graphM ![0,1,2,1] [(0,2),(1,3)]).out
#guard !(graphM ![0,1,2,1] [(1,1)]).out
#guard (graphM ![0,1,1,1,1] [(0,1),(1,2),(2,3),(3,4),(4,0),(0,2),(0,3),(1,3),(1,4),(2,4)]).out

end TetraStereo.Combinatorics.Universal.Mode
