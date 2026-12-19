import TetraStereo.Combinatorics.UniversalRingNetworkQuinolMask
import TetraStereo.Combinatorics.UniversalRingNetworkQuinolInk
import TetraStereo.Combinatorics.UniversalRingNetworkDecide

/-!
# The hidden group is the chemical graph stabilizer

The symmetric reference is a convenient representation of the full
constitutional group. It need not be observed. In particular no cell
or small-angle hypothesis is imposed on the comparison of conformers.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

def K := candidates Bond refPose
def States : Set (Table Site) := {E | ∃ y z, Circle y z ∧ T y z = E}
def Closed (X : Set (Table Site)) :=
  ∀ E ∈ X, ∀ g ∈ K, relabel g E ∈ X
def shape (E : Table Site) := (fun g => relabel g E) '' (K : Set (Perm Site))

variable {X : Set (Table Site)} {E F : Table Site} {g : Perm Site}

theorem candidates_iff (g : Perm Site) :
    g ∈ K ↔ g = 1 ∨ g = A ∨ g = B ∨ g = AB := by
  refine ⟨fun h => (four g).mp h.1,fun h => ⟨(four g).mpr h,?_⟩⟩
  rcases h with rfl|rfl|rfl|rfl
  · exact fun _ _ => rfl
  · exact (fixA (fun _ => 0) (fun _ => 64 * √2)).mpr rfl
  · exact (fixB ref_circle).mpr rfl
  exact (fixAB ref_circle).mpr (by simp)

theorem perm_iff (m : Marking Site) (hm : Marks Bond m) (g : Perm Site) :
    g ∈ stabilizer m (table refPose) ↔ Allowed m g := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  have e : ∀ i j, Bond (g i) (g j) ↔ Bond i j := fun i j => by
    rw [← hm,← hm,h.2 i j]
  exact ((candidates_iff g).mpr ((four g).mp e)).2

theorem isotope_difference :
    stabilizer (ink false) (table refPose) ≠ stabilizer (ink true) (table refPose) := by
  intro h
  have e := (perm_iff _ (ink_marks false) B).mpr ((plain _).mpr (.inr (.inr (.inl rfl))))
  rw [h,perm_iff _ (ink_marks true),coloured] at e
  rcases e with e|e <;> exact absurd (Equiv.congr_fun e (true,ipso)) (by decide)

theorem back (h : g ∈ K) (k : Perm Site) (hk : k ∈ K) : Commute g k := by
  rcases (candidates_iff _).mp h with rfl|rfl|rfl|rfl <;>
    rcases (candidates_iff _).mp hk with rfl|rfl|rfl|rfl <;>
    unfold Commute SemiconjBy <;> rfl

theorem shape_closed (E : Table Site) : Closed (shape E) := by
  rintro _ ⟨a,h,rfl⟩ b k
  exact ⟨a*b,K.mul_mem h k,rfl⟩

theorem shape_self (E : Table Site) : E ∈ shape E := ⟨1,K.one_mem,rfl⟩

theorem states_closed : Closed States := by
  rintro _ ⟨y,z,h,rfl⟩ k hk
  rcases (candidates_iff _).mp hk with rfl|rfl|rfl|rfl
  · exact ⟨y,z,h,rfl⟩
  · exact ⟨-y,z,fun i => by simpa only [Pi.neg_apply,neg_sq] using h i,(turnA y z).symm⟩
  · exact ⟨rev y,rev z,fun i => h (!i),(turnB y z).symm⟩
  exact ⟨-rev y,rev z,fun i => by simp only [rev,Pi.neg_apply,neg_sq]; exact h (!i),
    (turnAB y z).symm⟩

theorem fixA_forces_B (s : E ∈ States) (h : A ∈ mask E) : B ∈ mask E := by
  obtain ⟨y,z,k,rfl⟩ := s
  rw [fixA] at h
  exact (fixB k).mpr (by rw [h]; rfl)

theorem mask_conjugate (h : g ∈ K) (f : g ∈ mask E) :
    ∀ F ∈ shape E, g ∈ mask F := by
  rintro _ ⟨a,k,rfl⟩
  change Preserved _ _
  rw [← relabel_iff,relabel_mul,← (back h a k).eq,← relabel_mul,(relabel_iff _ _).mpr f]

theorem states_real (s : E ∈ States) :
    ∃ q : Site → V, Function.Injective q ∧ Locked Bond refPose q ∧ table q = E := by
  obtain ⟨y,z,h,rfl⟩ := s
  exact ⟨_,pose_injective y z,locked h,rfl⟩

assert_kernel_only candidates_iff
assert_kernel_only perm_iff
assert_kernel_only isotope_difference
assert_kernel_only back
assert_kernel_only shape_closed
assert_kernel_only shape_self
assert_kernel_only states_closed
assert_kernel_only fixA_forces_B
assert_kernel_only mask_conjugate
assert_kernel_only states_real

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
