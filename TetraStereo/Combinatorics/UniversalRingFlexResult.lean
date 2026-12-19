import TetraStereo.Combinatorics.UniversalRingFlexRead
import TetraStereo.Combinatorics.UniversalRingFlexCompress
import TetraStereo.Combinatorics.UniversalRingFlexNormal

/-!
# Sublinear recovery on an exact polygonal linkage

The schedule and the asymmetric table can be chosen before the hidden
marking or sensor. The bound counts equality-labelled readings, not the
work of finding the asymmetric shape. It applies to irregular centres.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open Universal.Choice.Orbit Equiv Recover
variable {n : ℕ} [NeZero n] {p : ZMod n → V} {U : Set (ZMod n → V)}

/-- Restriction to the known central geometry costs no extra readings. -/
theorem schedule (p : ZMod n → V) (hn : 5 ≤ n)
    {w k : ℕ} (area : n ≤ w*k) :
    ∃ Q : Finset (Perm (ZMod n)), Q.card ≤ w + 2*k + 2 ∧ Covers (candidates cycle p) Q := by
  obtain ⟨r,s,form⟩ := cycle_form hn
  obtain ⟨Q,le,sub,keep⟩ := compress (candidates cycle p) (ruler r s w k)
  refine ⟨Q,le.trans (ruler_count _ _ _ _),sub,?_⟩
  intro g hg
  obtain ⟨j,lt,e⟩ := form g (fun i l => (hg.1 i l).mpr)
  obtain ⟨a,ha,b,hb,t⟩ := ruler_cover (lt.trans_le area) e
  rw [← t] at hg ⊢
  exact keep a ha b hb hg

/-- The marking can refine the uncoloured skeleton arbitrarily. -/
def MarkedCycle (m : Marking (ZMod n)) := ∀ i j, m.bond i j ≠ 0 ↔ cycle i j

omit [NeZero n] in
theorem MarkedCycle.sub {m : Marking (ZMod n)} (h : MarkedCycle m) (p : ZMod n → V) :
    stabilizer m (table p) ≤ candidates cycle p := by
  intro g e
  refine ⟨fun i j => ?_,e.2⟩
  rw [← h,← h,e.1.2 i j]

def ExactRun (p : ZMod n → V) (U : Set (ZMod n → V))
    (Q : Finset (Perm (ZMod n))) (q : ZMod n → V) : Prop :=
  q ∈ U ∧ Locked cycle p q ∧ Function.Injective q ∧ Function.Injective (tag (table q)) ∧
  (∀ a ∈ Q, relabel a⁻¹ (table q) ∈ available cycle p U) ∧
  ∀ (Y : Type) [DecidableEq Y] (read : Table (ZMod n) → Y)
    (m : Marking (ZMod n)), MarkedCycle m → Faithful m read →
    ∀ g, g ∈ decodeRuler Q (observes read (table q)) ↔
      Allowed m g ∧ ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (g i)

theorem fixed_ring (hn : 5 ≤ n) (inj : Function.Injective p) (seed : ∃ i, Bent cycle p i)
    (hu : IsOpen U) (hp : p ∈ U) {w k : ℕ} (area : n ≤ w*k) :
    ∃ Q : Finset (Perm (ZMod n)), Q.card ≤ w + 2*k + 2 ∧
      ∃ᶠ q in 𝓝 p, ExactRun p U Q q := by
  obtain ⟨Q,budget,cov⟩ := schedule p hn area
  refine ⟨Q,budget,?_⟩
  apply ((cycle_link hn).window (by rwa [ZMod.card]) inj seed hu hp).mono
  rintro q ⟨u,len,iq,_,sep,avail⟩
  refine ⟨u,len,iq,sep,fun a ha => avail _ ((candidates cycle p).inv_mem (cov.1 a ha)),?_⟩
  intro Y _ read m mk h g
  rw [decode_fixed cov (tag_free sep) h (mk.sub p),← preserved_iff]
  rfl

theorem equilateral (hn : 5 ≤ n) (inj : Function.Injective p) (eq : EqualEdges cycle p)
    (hu : IsOpen U) (hp : p ∈ U) {w : ℕ} (width : n ≤ w^2) :
    ∃ Q : Finset (Perm (ZMod n)), Q.card ≤ 3*w + 2 ∧
      ∃ᶠ q in 𝓝 p, ExactRun p U Q q := by
  obtain ⟨Q,h,t⟩ := fixed_ring hn inj ((cycle_link hn).seed inj eq) hu hp
    (w := w) (k := w) (by simpa only [pow_two] using width)
  exact ⟨Q,by omega,t⟩

assert_kernel_only schedule
assert_kernel_only MarkedCycle.sub
assert_kernel_only fixed_ring
assert_kernel_only equilateral

end
end TetraStereo.Combinatorics.RingBoundary.Flex
