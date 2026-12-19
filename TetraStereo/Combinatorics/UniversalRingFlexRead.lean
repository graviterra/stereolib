import TetraStereo.Combinatorics.UniversalRingFlexWindow
import TetraStereo.Combinatorics.UniversalRingFlexRuler

/-!
# Reading only selected copies of one exact linkage

Each query address belongs to a known candidate group. The hidden
marking may reduce this group arbitrarily. The geometric input to one
query is an ordinary attainable table inside the same placement window.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open Universal.Choice.Orbit Equiv Recover
variable {I Y : Type} {bond : I → I → Prop} {p : I → V} {E : Table I}
  {m : Marking I} {read : Table I → Y}

def observes (read : Table I → Y) (E : Table I) (a : Perm I) :=
  read (relabel a⁻¹ E)

theorem comparison (faith : Faithful m read) (asym : free E)
    {a b : Perm I} (ha : a ∈ candidates bond p) (hb : b ∈ candidates bond p) :
    observes read E a = observes read E b ↔ a * b⁻¹ ∈ stabilizer m (table p) := by
  have fixed := (candidates bond p).mul_mem ha ((candidates bond p).inv_mem hb)
  unfold observes
  rw [faith]
  constructor
  · rintro ⟨g,v,h⟩
    rw [relabel_mul] at h
    have eq : a⁻¹ * g = b⁻¹ := Recover.injective asym h
    rw [← eq,mul_inv_cancel_left] at fixed ⊢
    exact ⟨v,fixed.2⟩
  intro h
  exact ⟨_,h.1,by rw [relabel_mul,inv_mul_cancel_left]⟩

variable [Fintype I] [DecidableEq I] [DecidableEq Y]
/-- A test schedule may be chosen before both the anonymous reading
scheme and the hidden marking. -/
def Covers (K : Subgroup (Perm I)) (Q : Finset (Perm I)) : Prop :=
  (∀ a ∈ Q, a ∈ K) ∧ ∀ g ∈ K, ∃ a ∈ Q, ∃ b ∈ Q, a * b⁻¹ = g

theorem decode_fixed {Q : Finset (Perm I)} (cov : Covers (candidates bond p) Q)
    (asym : free E) (faith : Faithful m read)
    (sub : stabilizer m (table p) ≤ candidates bond p) (g : Perm I) :
    g ∈ decodeRuler Q (observes read E) ↔ g ∈ stabilizer m (table p) := by
  rw [decodeRuler_iff]
  constructor
  · rintro ⟨a,ha,b,hb,eq,rfl⟩
    exact (comparison faith asym (cov.1 a ha) (cov.1 b hb)).mp eq
  intro h
  obtain ⟨a,ha,b,hb,eq⟩ := cov.2 _ (sub h)
  exact ⟨a,ha,b,hb,(comparison faith asym (cov.1 a ha) (cov.1 b hb)).mpr (eq.symm ▸ h),eq⟩

assert_kernel_only comparison
assert_kernel_only decode_fixed

end
end TetraStereo.Combinatorics.RingBoundary.Flex
