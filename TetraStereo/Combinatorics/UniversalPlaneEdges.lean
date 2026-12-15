import TetraStereo.Combinatorics.UniversalPlaneContract
import TetraStereo.Combinatorics.UniversalPlanePair
import TetraStereo.Combinatorics.UniversalPlaneLocal

/-!
# Binary constraints for three-row completion

Each ordered pair enforces distinctness and its optional directed
observation. A bond or nonbond interval adds another permission table.
The remaining requests can be evaluated after contracting the tables.
Each table is a fixed-size local operation in the template RAM model.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open HexagonCage.Runtime HexagonStrip
variable {I : Type}

def IsLength : Constraint I → Bool
  | .bond .. | .nonbond .. => true
  | _ => false

def restM (cs : List (Constraint I)) : Meter (List (Constraint I)) :=
  select cs fun c => unitOp (!IsLength c)

theorem restM_nil (cs : List (Constraint I)) (h : ∀ c ∈ cs, IsLength c = true) :
    (restM cs).out = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨mem, bad⟩ := List.mem_filter.mp hc
  change (!IsLength c) = true at bad
  simp [h c mem] at bad

theorem restM_length (cs : List (Constraint I)) : (restM cs).out.length ≤ cs.length :=
  List.length_filter_le _ _

theorem restM_steps (cs : List (Constraint I)) : (restM cs).steps = 2*cs.length + 1 := by
  simp only [restM, select, unitOp, cells_const, loop]
  omega

variable [DecidableEq I]

private def tabulate (i j : I) (p : (I → Bool) → Bool) : Edge I :=
  ⟨i, j, p (fun _ => false), p (fun k => decide (i = k))⟩

private theorem tabulate_iff (i j : I) (p : (I → Bool) → Bool)
    (h : ∀ f g, (f i = f j ↔ g i = g j) → p f = p g) (f : I → Bool) :
    (tabulate i j p).Allows f ↔ p f = true := by
  simp only [Edge.Allows, tabulate, beq_iff_eq]
  split
  · next eq => rw [h _ f (by simp [eq])]
  next ne =>
    have ij : i ≠ j := fun e => ne (congrArg f e)
    rw [h _ f (by simp [ne, ij])]

variable (F : Frame I)

private def fromRequest : Constraint I → List (Edge I)
  | .bond i j b => [tabulate i j (fun f => F.accepts f (.bond i j b))]
  | .nonbond i j b => [tabulate i j (fun f => F.accepts f (.nonbond i j b))]
  | _ => []

private theorem fromRequest_length (c : Constraint I) : (F.fromRequest c).length ≤ 1 := by
  cases c <;> simp [fromRequest]

private theorem length_iff (i j : I) (b : Band) (c : Constraint I)
    (hc : ∀ p : I → V, c.Holds p ↔ b.contains ‖p i - p j‖) (f : I → Bool) :
    (tabulate i j (fun g => F.accepts g c)).Allows f ↔ c.Holds (F.pose f) := by
  refine (tabulate_iff i j _ ?_ f).trans (F.accepts_iff f c)
  intro g h eq
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff, accepts_iff, hc, hc]
  have len : ‖F.pose g i - F.pose g j‖ = ‖F.pose h i - F.pose h j‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), pair_dist, pair_dist]
    simp only [eq]
  rw [len]

private theorem fromRequest_iff (c : Constraint I) (f : I → Bool) :
    (∀ e ∈ F.fromRequest c, e.Allows f) ↔ (IsLength c = true → c.Holds (F.pose f)) := by
  cases c with
  | bond i j b =>
    simpa [fromRequest, IsLength] using F.length_iff i j b (.bond i j b) (fun _ => .rfl) f
  | nonbond i j b =>
    simpa [fromRequest, IsLength] using F.length_iff i j b (.nonbond i j b) (fun _ => .rfl) f
  | _ => simp [fromRequest, IsLength]

variable (xs : List I) (O : I → I → Option ℚ) (cs : List (Constraint I))

private def pairBlockM : Meter (List (Edge I)) :=
  concatMap xs fun i => emit xs fun j => unitOp (tabulate i j (F.pair i j (O i j)))

private def requestBlockM : Meter (List (Edge I)) :=
  concatMap cs fun c => unitOp (F.fromRequest c)

def edgeM : Meter (List (Edge I)) := append (F.pairBlockM xs O) (F.requestBlockM cs)

private theorem pairBlock_iff (full : ∀ i, i ∈ xs) (f : I → Bool) :
    (∀ e ∈ (F.pairBlockM xs O).out, e.Allows f) ↔
      Function.Injective (F.pose f) ∧ ∀ i j d, O i j = some d →
        ‖F.pose f i - F.pose f j‖^2 = (d : ℝ) := by
  simp only [pairBlockM, concatMap, emit, unitOp, List.forall_mem_flatMap,
    List.forall_mem_map, full, forall_const, tabulate_iff _ _ _ (F.pair_parity _ _ _),
    pair_iff]
  exact ⟨fun h => ⟨fun i j eq => by_contra (fun n => (h i j).1 n eq),
    fun i j => (h i j).2⟩, fun h i j => ⟨fun n => h.1.ne n, h.2 i j⟩⟩

theorem edgeM_iff (full : ∀ i, i ∈ xs) (f : I → Bool) :
    ((∀ e ∈ (F.edgeM xs O cs).out, e.Allows f) ∧
      (∀ c ∈ (restM cs).out, c.Holds (F.pose f))) ↔
    Realizes cs (F.pose f) ∧ ∀ i j d, O i j = some d →
      ‖F.pose f i - F.pose f j‖^2 = (d : ℝ) := by
  simp only [edgeM, append, List.forall_mem_append, F.pairBlock_iff xs O full,
    requestBlockM, concatMap, unitOp, List.forall_mem_flatMap, fromRequest_iff,
    restM, select, List.mem_filter]
  constructor
  · rintro ⟨⟨⟨inj, obs⟩, lengths⟩, rest⟩
    refine ⟨⟨inj, ?_⟩, obs⟩
    intro c hc
    cases eq : IsLength c with
    | true => exact lengths c hc eq
    | false => exact rest c ⟨hc, by simp [eq]⟩
  rintro ⟨⟨inj, all⟩, obs⟩
  exact ⟨⟨⟨inj, obs⟩, fun c hc _ => all c hc⟩, fun c hc => all c hc.1⟩

private theorem pairBlock_length : (F.pairBlockM xs O).out.length ≤ xs.length^2 := by
  rw [sq]
  apply concat_length (le_refl _)
  intro i
  simp [emit]

theorem edgeM_length : (F.edgeM xs O cs).out.length ≤ xs.length^2 + cs.length := by
  simp only [edgeM, append, List.length_append]
  refine Nat.add_le_add (F.pairBlock_length xs O) ?_
  simpa only [Nat.mul_one] using (concat_length (le_refl cs.length) F.fromRequest_length)

theorem edgeM_steps :
    (F.edgeM xs O cs).steps ≤ 4*xs.length^2 + 2*xs.length + 3*cs.length + 3 := by
  have pairCost : (F.pairBlockM xs O).steps = 3*xs.length^2 + 2*xs.length + 1 := by
    simp only [pairBlockM, concatMap, emit, unitOp, List.length_map, cells_const, loop]
    ring
  have reqCost : (F.requestBlockM cs).steps ≤ loop cs.length 2 := by
    apply cells_le (le_refl _)
    intro c _
    exact Nat.add_le_add_left (F.fromRequest_length c) 1
  simp only [edgeM, append, pairCost]
  unfold loop at reqCost
  have := F.pairBlock_length xs O
  omega

assert_kernel_only edgeM_iff
assert_kernel_only edgeM_length
assert_kernel_only edgeM_steps
assert_kernel_only restM_length
assert_kernel_only restM_steps
assert_kernel_only restM_nil

end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
