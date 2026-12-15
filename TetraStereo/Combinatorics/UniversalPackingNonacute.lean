import TetraStereo.Combinatorics.UniversalPackingSchedule
import TetraStereo.Combinatorics.UniversalPackingTower

/-!
# Quadratic-tower witnesses in arbitrary networks with nonacute bonds

A feasible nonacute placement admits a regular sweep regardless of cycle
incidence. Every open neighborhood contains an injective realization
with the same rational squared edge lengths in a single quadratic tower.
A right angle at the input may become acute. Strict obtuseness is open.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

namespace Net
variable (G : Net I) [DecidableRel G.edge] [DecidableEq I] [Fintype I]

def Witness (U : Set (I → V)) (xs : List I) (z : UniversalStereo.Coord I → ℚ) : Prop :=
  let q := reconstruct (G.rows xs) z
  xs.Nodup ∧ (∀ i, i ∈ xs) ∧ Ordered (G.rows xs) ∧
    (G.rows xs).length ≤ Fintype.card I - 1 ∧
    q ∈ U ∧ Function.Injective q ∧ G.Lengths q ∧ Regular (G.rows xs) q ∧
    ShortField (G.rows xs).length q

theorem witness_of_order {p : I → V} (ip : Function.Injective p) (m : G.Lengths p)
    {xs : List I} (nd : xs.Nodup) (full : ∀ i, i ∈ xs) (ok : G.Independent p xs)
    {U : Set (I → V)} (o : IsOpen U) (u : p ∈ U) : ∃ z, G.Witness U xs z := by
  have s := G.schedule nd ok
  have eq (q) := (s.exactness q).trans (G.on_full full q)
  obtain ⟨z,⟨v,inj⟩,sol,reg,field⟩ := tower_witness _ s.ordered ((eq p).mpr m) s.regular
    (o.inter Hinge.injective_open) ⟨u,ip⟩
  have size : xs.length ≤ Fintype.card I := by
    rw [← List.toFinset_card_of_nodup nd]
    exact Finset.card_le_univ _
  exact ⟨z,nd,full,s.ordered,(G.rows_length xs).trans (Nat.sub_le_sub_right size 1),
    v,inj,(eq _).mp sol,reg,field⟩

theorem witness {p : I → V} (ip : Function.Injective p) (m : G.Lengths p)
    (ha : G.Nonacute p) {U : Set (I → V)} (o : IsOpen U) (u : p ∈ U) :
    ∃ xs z, G.Witness U xs z := by
  obtain ⟨_,xs,nd,full,lt⟩ := height_order ip
  exact ⟨xs,G.witness_of_order ip m nd full (G.independent_of_height ha lt) o u⟩

omit [DecidableRel G.edge] [DecidableEq I] [Fintype I] in
def Obtuse (p : I → V) : Prop :=
  ∀ i j k, G.edge i j → G.edge i k → j ≠ k → ⟪p j-p i,p k-p i⟫_ℝ < 0

omit [DecidableRel G.edge] [DecidableEq I] in
theorem obtuse_open : IsOpen {p : I → V | G.Obtuse p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change ∀ᶠ q in 𝓝 p, G.Obtuse q
  simp only [Obtuse,eventually_all]
  intro i j k a b ne
  have f : Continuous (fun q : I → V => ⟪q j-q i,q k-q i⟫_ℝ) := by fun_prop
  exact f.continuousAt.eventually (gt_mem_nhds (hp i j k a b ne))

theorem obtuse_iff {U : Set (I → V)} (o : IsOpen U) :
    (∃ p ∈ U, Function.Injective p ∧ G.Lengths p ∧ G.Obtuse p) ↔
    ∃ xs z, G.Witness (U ∩ {p | G.Obtuse p}) xs z := by
  constructor
  · rintro ⟨p,u,ip,m,g⟩
    have ha : G.Nonacute p := fun i j k a b ne => (g i j k a b ne).le
    exact G.witness ip m ha (o.inter G.obtuse_open) ⟨u,g⟩
  rintro ⟨xs,z,h⟩
  obtain ⟨_,_,_,_,⟨u,g⟩,ip,m,_⟩ := h
  exact ⟨_,u,ip,m,g⟩

assert_kernel_only witness_of_order
assert_kernel_only witness
assert_kernel_only obtuse_open
assert_kernel_only obtuse_iff
end Net
end
end TetraStereo.Combinatorics.Universal.Packing
