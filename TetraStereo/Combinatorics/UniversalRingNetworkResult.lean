import TetraStereo.Combinatorics.UniversalRingNetworkFast
import TetraStereo.Combinatorics.UniversalRingNetworkDecide
import TetraStereo.Combinatorics.UniversalRingNetworkHinge
import TetraStereo.Combinatorics.UniversalRingNetworkQueryBudget
import TetraStereo.Combinatorics.UniversalRingNetworkQueryKernel

/-!
# Arbitrary ring networks with all bonded distances fixed

The whole central cell and the local experiment are separate decisions.
Each decision tests ordinary readings and joint readings independently.
A constructive geometric sufficient condition bypasses real elimination.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex
noncomputable section

variable {I Y : Type} {bond : I → I → Prop} {D E F : Table I} {p : I → V}
  {m : Marking I} {read : Table I → Y} {a b : Perm I}


variable [Fintype I]

/-- One nearby probe works for every marking, with all copies actually
realizable in the specified open placement window. -/
theorem hinged_reconstruction (hinges : BlockHinges bond p) (hp : Function.Injective p)
    {U : Set (I → V)} (hu : IsOpen U) (mem : p ∈ U) :
    ∃ᶠ q in 𝓝 p, q ∈ U ∧ Locked bond p q ∧ Function.Injective q ∧
    ∀ g ∈ candidates bond p, relabel g (table q) ∈ available bond p U ∧
      ∀ m, Marks bond m → ∀ (Y : Type) (read : Table I → Y), Faithful m read →
        (read (table q) = read (relabel g (table q)) ↔ g ∈ stabilizer m (table p)) := by
  have n := nearby_copies hu mem ((cell_open (table p)).mem_nhds (center (table p)))
  have stay : ∀ᶠ q in 𝓝 p, q ∈ U := hu.mem_nhds mem
  apply ((hinges.separate hp).and_eventually (stay.and n)).mono
  rintro q ⟨⟨lock,inj,e,clean⟩,inside,copies⟩
  refine ⟨inside,lock,inj,fun g k =>
    ⟨copies_locked lock inj k (copies g k.2).2,fun m hm _ read faith => ?_⟩⟩
  rw [response faith e k.2]
  constructor
  · rintro ⟨b,h,t⟩
    have z := clean _ ((candidates bond p).mul_mem k ((candidates bond p).inv_mem
      (supported hm h))) t
    rwa [mul_inv_eq_one.mp z]
  exact fun h => ⟨g,h,by rw [mul_inv_cancel]; exact fun _ _ => rfl⟩

variable [DecidableEq I] (sites : List I) (bond : I → I → Prop)
  [DecidableRel bond] (d : I × I → ℚ)
  (full : ∀ i, i ∈ sites) (hd : (fun ij => (d ij : ℝ)) = table p)
  (hp : Function.Injective p)

include full hd hp

/-- One and the same list of feasible masks answers both questions. -/
theorem decisions :
    (fastOrdinaryCheck sites bond d (spectrum sites bond d) = true ↔
      OrdinaryIdentifies bond p (family bond (table p))) ∧
    (jointCheck sites bond d (spectrum sites bond d) = true ↔
      JointIdentifies bond p (family bond (table p))) := by
  have t : Represents (spectrum sites bond d) (family bond (table p)) := by
    intro S
    rw [mem_spectrum sites bond d full S,hd]
    rfl
  rw [fastOrdinaryCheck_eq sites bond d full hd]
  exact ⟨ordinaryCheck_iff sites bond d full hd (full_window bond hp) t,
    jointCheck_iff sites bond d full hd (full_window bond hp) t⟩

/-- The radius can shrink arbitrarily after the mask computation.
All quantifiers in the geometry are over real placements. -/
theorem local_decisions :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
    (fastOrdinaryCheck sites bond d (localSpectrum sites bond d) = true ↔
      OrdinaryIdentifies bond p (ball bond p r)) ∧
    (jointCheck sites bond d (localSpectrum sites bond d) = true ↔
      JointIdentifies bond p (ball bond p r)) := by
  obtain ⟨δ,pos,eq⟩ := local_masks bond p
  refine ⟨δ,pos,fun r h le => ?_⟩
  have t : Represents (localSpectrum sites bond d) (ball bond p r) := by
    intro S
    rw [mem_localSpectrum sites bond d full S,hd,eq r h le]
  rw [fastOrdinaryCheck_eq sites bond d full hd]
  exact ⟨ordinaryCheck_iff sites bond d full hd (local_window bond hp h) t,
    jointCheck_iff sites bond d full hd (local_window bond hp h) t⟩

assert_kernel_only hinged_reconstruction
assert_kernel_only decisions
assert_kernel_only local_decisions

end
end TetraStereo.Combinatorics.RingBoundary.Network
