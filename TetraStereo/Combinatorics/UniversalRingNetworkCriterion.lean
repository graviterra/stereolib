import TetraStereo.Combinatorics.UniversalRingNetworkJoint

/-!
# The sharp criterion for common-correspondence reconstruction

No hidden group or arbitrary-subgroup assumption occurs in the criterion.
It is a condition on the skeleton and the realizable distance tables.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex
noncomputable section

variable {I Y : Type} {bond : I → I → Prop} {D E F : Table I} {p : I → V}
  {m : Marking I} {read : Table I → Y} {a b : Perm I}

variable {X P : Set (Table I)} {K : Subgroup (Perm I)}

/-- An observation window, closed under the known candidates. -/
structure Window (bond : I → I → Prop) (p : I → V) (X : Set (Table I)) : Prop where
  base : table p ∈ X
  real : X ⊆ family bond (table p)
  copies : ∀ a ∈ candidates bond p, ∀ E ∈ X, relabel a E ∈ X

theorem full_window (bond : I → I → Prop) (hp : Function.Injective p) :
    Window bond p (family bond (table p)) :=
  ⟨center_mem bond hp,Subset.rfl,fun _ h _ e => copy_mem e h⟩

/-- Can all valid markings be distinguished up to their central group
using finite records of pairs from X? -/
def JointIdentifies (bond : I → I → Prop) (p : I → V) (X : Set (Table I)) :=
  ∀ m m', Marks bond m → Marks bond m' →
    (∀ R : Set (Table I × Table I), R.Finite → R ⊆ X ×ˢ X → (common m R ↔ common m' R)) →
    stabilizer m (table p) = stabilizer m' (table p)

def Separates (K : Subgroup (Perm I)) (C : Set (Set (Perm I))) :=
  ∀ a ∈ K, a ≠ 1 → ∃ S ∈ C, a ∉ S

theorem separates_iff :
    Separates K (mask '' X) ↔ blind K X = ⊥ := by
  rw [eq_bot_iff]
  constructor
  · intro h g hg
    change g = 1
    by_contra ne
    obtain ⟨_,⟨E,e,rfl⟩,no⟩ := h g hg.1 ne
    exact no (hg.2 E e)
  intro h g hg ne
  by_contra! bad
  exact ne (h (show g ∈ blind K X from ⟨hg,fun E e => bad _ (mem_image_of_mem _ e)⟩))

theorem joint_criterion [Fintype I] (w : Window bond p X) :
    JointIdentifies bond p X ↔ Separates (candidates bond p) (mask '' X) := by
  rw [separates_iff,eq_bot_iff]
  constructor
  · intro id a hin
    change a = 1
    by_contra ne
    obtain ⟨u,v,hu,hv,diff,eq⟩ := hidden_pair (fun _ e => (w.real e).1) hin ne
    exact diff (id u v hu hv fun R _ r => eq R r)
  intro h m m' hm hm' data
  obtain ⟨P,fin,panel,_⟩ := finite_panel X
  have eq : solve (candidates bond p) (table p) P (common m) =
      solve (candidates bond p) (table p) P (common m') := by
    ext a
    apply and_congr_right
    intro ha
    obtain ⟨f,s⟩ := valid_test panel fin w.base (w.copies a ha)
    exact data _ f s
  rw [solve_exact panel hm (le_trans h bot_le),solve_exact panel hm' (le_trans h bot_le)] at eq
  exact SetLike.coe_injective eq

variable [Fintype I]

def ball (bond : I → I → Prop) (p : I → V) (r : ℝ) :=
  family bond (table p) ∩ Metric.ball (table p) r

theorem local_window (bond : I → I → Prop) (hp : Function.Injective p) {r : ℝ}
    (hr : 0 < r) : Window bond p (ball bond p r) := by
  refine ⟨⟨center_mem bond hp,Metric.mem_ball_self hr⟩,fun _ e => e.1,?_⟩
  rintro g h E ⟨e,s⟩
  refine ⟨copy_mem e h,(dist_pi_lt_iff hr).mpr ?_⟩
  rintro ⟨i,j⟩
  simpa only [relabel,h.2 i j] using (dist_pi_lt_iff hr).mp
    (show dist E (table p) < r from s) (g i,g j)

theorem local_masks (bond : I → I → Prop) (p : I → V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      mask '' ball bond p r = germs (family bond (table p)) (table p) := by
  obtain ⟨W,w,hw⟩ := stable_germs (family bond (table p)) (table p)
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp w
  exact ⟨δ,pos,fun _ h l => hw _ (Metric.ball_mem_nhds _ h) ((Metric.ball_subset_ball l).trans sub)⟩

theorem joint_local (bond : I → I → Prop) (hp : Function.Injective p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      (JointIdentifies bond p (ball bond p r) ↔
        Separates (candidates bond p) (germs (family bond (table p)) (table p))) := by
  obtain ⟨δ,h,g⟩ := local_masks bond p
  exact ⟨δ,h,fun r hr le => by rw [joint_criterion (local_window bond hp hr),g r hr le]⟩

assert_kernel_only full_window
assert_kernel_only separates_iff
assert_kernel_only joint_criterion
assert_kernel_only local_window
assert_kernel_only local_masks
assert_kernel_only joint_local

end
end TetraStereo.Combinatorics.RingBoundary.Network
