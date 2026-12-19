import TetraStereo.Combinatorics.UniversalRingFlexInk
import TetraStereo.Combinatorics.UniversalRingFlexGenerate
import TetraStereo.Combinatorics.UniversalRingFlexSquareAll

/-! # Sharp fixed-sample recovery with exact bond lengths

The upper bound works at any injective ring with one bend. The matching
lower bound concerns fixed addresses on one free orbit at a regular
polygon and uses just two colours on directed edges.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open Universal.Choice.Orbit Equiv Recover

variable {n : ℕ} [NeZero n] {p : ZMod n → V} {U : Set (ZMod n → V)}
  {Y : Type} [DecidableEq Y] {m : Marking (ZMod n)} {read : Table (ZMod n) → Y}

theorem generated_answer (hn : 5 ≤ n)
    {Q : Finset (Perm (ZMod n))} (res : Resolves (candidates cycle p) Q)
    {E : Table (ZMod n)} (asym : free E) (faith : Faithful m read)
    (mark : MarkedCycle m) (g : Perm (ZMod n)) :
    g ∈ generate (2*n) (decodeRuler Q (observes read E)) ↔
      Allowed m g ∧ ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (g i) := by
  let T := Finset.univ.image (act n)
  have bound : T.card ≤ 2*n := Finset.card_image_le.trans (by
    rw [Finset.card_univ,DihedralGroup.card])
  have ans := recover_sparse res asym faith (mark.sub p)
  have cover : ∀ x ∈ Subgroup.closure (↑(decodeRuler Q (observes read E)) :
      Set (Perm (ZMod n))), x ∈ T := by
    rw [ans]
    intro x h
    obtain ⟨y,e⟩ := act_onto hn x (fun i j => ((mark.sub p h).1 i j).mpr)
    exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,e⟩
  rw [generate_in _ cover bound,ans,← preserved_iff]
  rfl

/-- This specifies the input geometry, available deformations, and the
equality-only reconstruction algorithm. No choice of marking is used to
choose the shape or the addresses. -/
def SparseRun (p : ZMod n → V) (U : Set (ZMod n → V))
    (Q : Finset (Perm (ZMod n))) (q : ZMod n → V) : Prop :=
  q ∈ U ∧ Locked cycle p q ∧ Function.Injective q ∧ Function.Injective (tag (table q)) ∧
  (∀ a ∈ Q, relabel a⁻¹ (table q) ∈ available cycle p U) ∧
  ∀ (Y : Type) [DecidableEq Y] (read : Table (ZMod n) → Y)
    (m : Marking (ZMod n)), MarkedCycle m → Faithful m read →
    ∀ g, g ∈ generate (2*n) (decodeRuler Q (observes read (table q))) ↔
      Allowed m g ∧ ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (g i)

theorem factored (hn : 5 ≤ n) (inj : Function.Injective p) (seed : ∃ i, Bent cycle p i)
    (hu : IsOpen U) (hp : p ∈ U) {w k : ℕ} [NeZero w] (area : n = w*k) :
    ∃ Q : Finset (Perm (ZMod n)), Q.card ≤ w + k ∧ Resolves (candidates cycle p) Q ∧
      ∃ᶠ q in 𝓝 p, SparseRun p U Q q := by
  obtain ⟨sep,size⟩ := Square.factor_pair area
  obtain ⟨Q,le,res⟩ := restrict_sample (act n) (candidates cycle p)
    (fun g e => act_onto hn g (fun i j => (e.1 i j).mpr)) sep
  refine ⟨Q,le.trans size,res,?_⟩
  apply ((cycle_link hn).window (by rwa [ZMod.card]) inj seed hu hp).mono
  rintro q ⟨u,len,iq,_,tags,avail⟩
  exact ⟨u,len,iq,tags,fun a ha => avail _ ((candidates cycle p).inv_mem (res.1 a ha)),
    fun _ _ _ _ mk h => generated_answer hn res (tag_free tags) h mk⟩

theorem square_ring (hn : 5 ≤ n) (inj : Function.Injective p) (eq : EqualEdges cycle p)
    (hu : IsOpen U) (hp : p ∈ U) {w : ℕ} (sq : n = w^2) :
    ∃ Q : Finset (Perm (ZMod n)), Q.card ≤ 2*w ∧ Resolves (candidates cycle p) Q ∧
      ∃ᶠ q in 𝓝 p, SparseRun p U Q q := by
  haveI : NeZero w := ⟨fun z => by rw [z] at sq; norm_num at sq; omega⟩
  simpa only [two_mul] using factored hn inj ((cycle_link hn).seed inj eq) hu hp
    (sq.trans (pow_two w))

assert_kernel_only generated_answer
assert_kernel_only factored
assert_kernel_only square_ring

end
end TetraStereo.Combinatorics.RingBoundary.Flex
