import TetraStereo.Combinatorics.UniversalRingNetworkCompute
import Mathlib.Data.Finset.Powerset

/-!
# Search inside the ambient group instead of enumerating markings

For a subgroup H, give each vertex the colour of its H-orbit. Do
the same for ordered present edges, keeping absence distinct. These
are the finest colours that can possibly admit H. If they still
admit another ambient symmetry then no marking can realize exactly H.

The executable search ranges over subsets of the known ambient group,
with early rejection by identity and product tests. It does not assume
all subgroups are realizable. The cost remains exponential in the
size of the ambient group.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Set Universal.Choice.Orbit Equiv Recover Flex

variable {I : Type} [DecidableEq I]

private def vertexTrace (H : Finset (Perm I)) (i : I) := H.image fun a => a i

private def edgeTrace (H : Finset (Perm I)) (ij : I × I) :=
  H.image fun a => (a ij.1,a ij.2)

variable (sites : List I) (bond : I → I → Prop) [DecidableRel bond]

/-- The canonical marking for a proposed group. This construction is
used for the proof only. The test compares orbit sets directly. -/
def traceMark (H : Finset (Perm I)) : Marking I :=
  ⟨fun i => (sites.map (vertexTrace H)).idxOf (vertexTrace H i),
    fun i j => if bond i j then
      ((sites.product sites).map (edgeTrace H)).idxOf (edgeTrace H (i,j)) + 1
    else 0⟩

theorem traceMark_marks (H : Finset (Perm I)) : Marks bond (traceMark sites bond H) := by
  intro i j
  by_cases e : bond i j <;> simp [traceMark,e]

variable [Fintype I]

private def traceTest (H : Finset (Perm I)) (a : Perm I) : Bool :=
  decide ((∀ i, vertexTrace H (a i) = vertexTrace H i) ∧
    ∀ i j, bond i j → edgeTrace H (a i,a j) = edgeTrace H (i,j))

variable (D : I × I → ℚ)

def fastGroups : Finset (Finset (Perm I)) :=
  let K := ambient sites bond D
  K.powerset.filter fun H =>
    1 ∈ H ∧ (bounded H fun a => bounded H fun b => decide (a * b ∈ H)) = true ∧ K.filter (fun a => traceTest bond H a) = H

variable {p : I → V} (full : ∀ i, i ∈ sites) (hd : (fun ij => (D ij : ℝ)) = table p)

include full in
private theorem traceTest_iff (H : Finset (Perm I)) {a : Perm I}
    (ha : a ∈ candidates bond p) :
    traceTest bond H a = true ↔ Allowed (traceMark sites bond H) a := by
  have v (i : I) : vertexTrace H i ∈ sites.map (vertexTrace H) :=
    List.mem_map.mpr ⟨i,full i,rfl⟩
  have e (i j : I) : edgeTrace H (i,j) ∈ (sites.product sites).map (edgeTrace H) :=
    List.mem_map.mpr ⟨(i,j),List.mem_product.mpr ⟨full i,full j⟩,rfl⟩
  rw [traceTest,decide_eq_true_eq,Allowed]
  refine and_congr (forall_congr' fun i => (List.idxOf_inj (v (a i))).symm)
    (forall_congr' fun i => forall_congr' fun j => ?_)
  by_cases b : bond i j
  · simp only [traceMark,ha.1 i j,b,if_true,Nat.succ.injEq,true_implies,
      List.idxOf_inj (e (a i) (a j))]
  simp [traceMark,ha.1 i j,b]

variable {H : Finset (Perm I)} {m : Marking I}

private theorem traceTest_on_group (eq : (↑H : Set (Perm I)) = stabilizer m (table p))
    {a : Perm I} (ha : a ∈ H) : traceTest bond H a = true := by
  have mem (g : Perm I) : g ∈ H ↔ g ∈ stabilizer m (table p) :=
    Set.ext_iff.mp eq g
  have shift {T : Type} [DecidableEq T] (f : Perm I → T) :
      H.image (fun b => f (b*a)) = H.image f := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b*a,(mem _).mpr ((stabilizer m _).mul_mem ((mem _).mp hb) ((mem _).mp ha)),rfl⟩
    rintro ⟨b,hb,rfl⟩
    exact ⟨b*a⁻¹,(mem _).mpr ((stabilizer m _).mul_mem ((mem _).mp hb)
      ((stabilizer m _).inv_mem ((mem _).mp ha))),by rw [inv_mul_cancel_right]⟩
  rw [traceTest,decide_eq_true_eq]
  exact ⟨fun i => shift (fun b => b i),fun i j _ => shift (fun b => (b i,b j))⟩

private theorem traceTest_refines (hm : Marks bond m)
    (eq : (↑H : Set (Perm I)) = stabilizer m (table p))
    {a : Perm I} (ha : a ∈ candidates bond p)
    (pass : traceTest bond H a = true) : a ∈ H := by
  have mem (g : Perm I) : g ∈ H ↔ g ∈ stabilizer m (table p) :=
    Set.ext_iff.mp eq g
  have unit := (mem _).mpr (stabilizer m (table p)).one_mem
  rw [traceTest,decide_eq_true_eq] at pass
  refine (mem _).mpr ⟨⟨fun i => ?_,fun i j => ?_⟩,ha.2⟩
  · have v : a i ∈ vertexTrace H i := by
      rw [← pass.1 i]
      exact Finset.mem_image.mpr ⟨1,unit,rfl⟩
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp v
    rw [← e]
    exact ((mem _).mp hb).1.1 i
  by_cases edge : bond i j
  · have v : (a i,a j) ∈ edgeTrace H (i,j) := by
      rw [← pass.2 i j edge]
      exact Finset.mem_image.mpr ⟨1,unit,rfl⟩
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp v
    obtain ⟨u,v⟩ := Prod.mk.inj e
    rw [← u,← v]
    exact ((mem _).mp hb).1.2 i j
  have absent (i j : I) (h : ¬ bond i j) : m.bond i j = 0 :=
    not_ne_iff.mp (mt (hm i j).mp h)
  rw [absent i j edge,absent (a i) (a j) (mt (ha.1 i j).mp edge)]

include full hd in
theorem fastGroups_eq : fastGroups sites bond D = groups sites bond D := by
  ext H
  rw [fastGroups,Finset.mem_filter,Finset.mem_powerset,groups_iff sites bond D full hd]
  simp only [bounded_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,_,fixed⟩
    have marks := traceMark_marks sites bond H
    refine ⟨traceMark sites bond H,marks,Set.ext fun a => ?_⟩
    change a ∈ H ↔ a ∈ stabilizer (traceMark sites bond H) (table p)
    have e : a ∈ H ↔ a ∈ (ambient sites bond D).filter (fun a => traceTest bond H a) := by
      rw [fixed]
    rw [e,Finset.mem_filter,ambient_iff sites bond D full hd]
    exact ⟨fun h => ⟨(traceTest_iff sites bond full H h.1).mp h.2,h.1.2⟩,
      fun h => ⟨supported marks h,(traceTest_iff sites bond full H (supported marks h)).mpr h.1⟩⟩
  rintro ⟨m,hm,eq⟩
  have mem (g : Perm I) : g ∈ H ↔ g ∈ stabilizer m (table p) :=
    Set.ext_iff.mp eq g
  have sub : H ⊆ ambient sites bond D :=
    fun g hg => (ambient_iff sites bond D full hd g).mpr (supported hm ((mem g).mp hg))
  refine ⟨sub,(mem _).mpr (stabilizer m _).one_mem,
    fun a ha b hb => (mem _).mpr ((stabilizer m _).mul_mem ((mem _).mp ha) ((mem _).mp hb)),?_⟩
  ext a
  rw [Finset.mem_filter,ambient_iff sites bond D full hd]
  exact ⟨fun h => traceTest_refines bond hm eq h.1 h.2,
    fun h => ⟨supported hm ((mem _).mp h),traceTest_on_group bond eq h⟩⟩

def fastOrdinaryCheck (C : Finset (Finset (Perm I))) : Bool :=
  uniqueGroups (ambient sites bond D) (fastGroups sites bond D) C

def fastDecode (C : Finset (Finset (Perm I))) (data : Finset (Perm I) → Perm I → Bool) :=
  fitGroups (ambient sites bond D) (fastGroups sites bond D) C data

include full hd in
theorem fastOrdinaryCheck_eq : fastOrdinaryCheck sites bond D = ordinaryCheck sites bond D := by
  funext C
  unfold fastOrdinaryCheck
  rw [fastGroups_eq sites bond D full hd]
  rfl

include full hd in
theorem fastDecode_eq : fastDecode sites bond D = decode sites bond D := by
  funext C data
  unfold fastDecode
  rw [fastGroups_eq sites bond D full hd]
  rfl

assert_kernel_only fastOrdinaryCheck_eq
assert_kernel_only fastDecode_eq

assert_kernel_only traceMark_marks
assert_kernel_only fastGroups_eq

end TetraStereo.Combinatorics.RingBoundary.Network
