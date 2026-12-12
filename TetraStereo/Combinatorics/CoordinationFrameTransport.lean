import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group
import TetraStereo.KernelOnly

/-! # Shared relabelling of coordination frames

At site i a registered frame is a port permutation. Right multiplication by
the template's specified rotation subgroup changes its local representative.
One automorphism of the whole constitution acts on the entire family of
frames and may permute sites. The action and rotation subgroups are inputs:
the group-theoretic criterion requires their chemical identification.

For two distinguished cores attached to the same bundle of ports, an allowed
relabeling multiplies both frames on the left by the same element. Only the
full common port action gives the unrestricted relative double-coset test.
-/

namespace TetraStereo.Combinatorics.CoordinationFrameTransport

section Family

variable {I Γ : Type*} {P : I → Type*} [Group Γ] [∀ i, Group (P i)]
  [MulAction Γ ((i : I) → P i)]

/-- Representatives of one assignment differ by a permitted local rotation
at every core. The sites may have different port groups. -/
def locallySame (R : (i : I) → Subgroup (P i)) (x y : (i : I) → P i) : Prop :=
  ∀ i, (x i)⁻¹ * y i ∈ R i

private theorem local_refl (R : (i : I) → Subgroup (P i)) (x : (i : I) → P i) :
    locallySame R x x := fun i => by simp

private theorem local_symm {R : (i : I) → Subgroup (P i)} {x y : (i : I) → P i}
    (h : locallySame R x y) : locallySame R y x := fun i => by
  simpa only [mul_inv_rev, inv_inv] using (R i).inv_mem (h i)

private theorem local_trans {R : (i : I) → Subgroup (P i)} {x y z : (i : I) → P i}
    (h : locallySame R x y) (k : locallySame R y z) : locallySame R x z := fun i => by
  simpa [mul_assoc] using (R i).mul_mem (h i) (k i)

/-- All registered assignments representing the same molecular state. -/
def globalClass (Γ : Type*) [Group Γ] [MulAction Γ ((i : I) → P i)]
    (R : (i : I) → Subgroup (P i)) (x : (i : I) → P i) : Set ((i : I) → P i) :=
  {y | ∃ g : Γ, locallySame R (g • x) y}

/-- A constitution automorphism must send alternative representatives to
alternative representatives of the transported state. -/
def preservesLocal (Γ : Type*) [Group Γ] [MulAction Γ ((i : I) → P i)]
    (R : (i : I) → Subgroup (P i)) : Prop :=
  ∀ (g : Γ) (x y), locallySame R x y → locallySame R (g • x) (g • y)

/-- One common constitution automorphism suffices for the whole record.
The residual rotations are independent and need not have the same group. -/
theorem globalClass_eq_iff (R : (i : I) → Subgroup (P i)) (compat : preservesLocal Γ R)
    (x y : (i : I) → P i) :
    globalClass Γ R x = globalClass Γ R y ↔
      ∃ (g : Γ) (r : (i : I) → R i), ∀ i, y i = (g • x) i * (r i : P i) := by
  constructor
  · intro eq
    have hy : y ∈ globalClass Γ R y := ⟨1, by simpa using local_refl R y⟩
    obtain ⟨g, h⟩ := eq.symm ▸ hy
    exact ⟨g, fun i => ⟨((g • x) i)⁻¹ * y i, h i⟩, fun i => by simp⟩
  · rintro ⟨g, r, hr⟩
    have h : locallySame R (g • x) y := fun i => by
      rw [hr i]
      simp
    ext z
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a * g⁻¹, local_trans ?_ ha⟩
      have transported := compat (a * g⁻¹) _ _ (local_symm h)
      simpa [smul_smul, mul_assoc] using transported
    · rintro ⟨b, hb⟩
      refine ⟨b * g, local_trans ?_ hb⟩
      simpa [smul_smul] using compat b _ _ h

end Family

section Joined

variable {G : Type*} [Group G]

/-- Both sites see the same permutation of their shared registered ligands.
The two intrinsic rotation subgroups need not coincide. -/
def joined (B H K : Subgroup G) (p q : G × G) : Prop :=
  ∃ s ∈ B, ∃ h ∈ H, ∃ k ∈ K, q.1 = s * p.1 * h ∧ q.2 = s * p.2 * k

/-- Matching of the right core's local ports into the left core's frame. -/
def relative (p : G × G) : G := p.1⁻¹ * p.2

/-- For an arbitrary allowed common port subgroup, the first local rotation
determines the only possible common relabeling. This extra membership test
retains restrictions imposed by the rest of the constitution. -/
theorem joined_iff_relative_with_allowed (B H K : Subgroup G) (p q : G × G) :
    joined B H K p q ↔ ∃ u ∈ H, ∃ v ∈ K,
      relative q = u * relative p * v ∧ q.1 * u * p.1⁻¹ ∈ B := by
  constructor
  · rintro ⟨s, hs, h, hh, k, hk, left, right⟩
    refine ⟨h⁻¹, H.inv_mem hh, k, hk, ?_, ?_⟩
    · rw [relative, relative, left, right]
      group
    · have eq : q.1 * h⁻¹ * p.1⁻¹ = s := by rw [left]; group
      exact eq ▸ hs
  · rintro ⟨u, hu, v, hv, eq, allowed⟩
    refine ⟨q.1 * u * p.1⁻¹, allowed, u⁻¹, H.inv_mem hu, v, hv, ?_, ?_⟩
    · group
    · calc
        q.2 = q.1 * relative q := by simp [relative]
        _ = (q.1 * u * p.1⁻¹) * p.2 * v := by rw [eq, relative]; group

/-- For the full diagonal common-ligand action, a double coset is a
complete invariant of the ordered two-core configuration. -/
theorem joined_top_iff_doubleCoset (H K : Subgroup G) (p q : G × G) :
    joined ⊤ H K p q ↔
      DoubleCoset.doubleCoset (relative p) H K = DoubleCoset.doubleCoset (relative q) H K := by
  rw [joined_iff_relative_with_allowed]
  constructor
  · rintro ⟨u, hu, v, hv, eq, _⟩
    exact DoubleCoset.rel_iff.mpr ⟨u, hu, v, hv, eq⟩
  · intro eq
    obtain ⟨u, hu, v, hv, witness⟩ := DoubleCoset.rel_iff.mp eq
    exact ⟨u, hu, v, hv, witness, Subgroup.mem_top _⟩

/-- Every double-coset class is realized by a joined pair. -/
theorem relative_surjective : Function.Surjective (relative : G × G → G) :=
  fun a => ⟨(1, a), by simp [relative]⟩

/-- For arbitrarily many joined cores on the same port bundle, choosing one
inverse rotation of the anchor fixes the only possible ligand relabeling.
The same anchor rotation has to realize every relative-frame comparison. -/
theorem anchored_family_iff {I : Type*} (B : Subgroup G) (R : I → Subgroup G)
    (anchor : I) (p q : I → G) :
    (∃ s ∈ B, ∀ i, ∃ h ∈ R i, q i = s * p i * h) ↔
      ∃ u ∈ R anchor, q anchor * u * (p anchor)⁻¹ ∈ B ∧
        ∀ i, ∃ v ∈ R i, (q anchor)⁻¹ * q i = u * ((p anchor)⁻¹ * p i) * v := by
  constructor
  · rintro ⟨s, hs, frames⟩
    obtain ⟨h, hh, base⟩ := frames anchor
    refine ⟨h⁻¹, (R anchor).inv_mem hh, ?_, ?_⟩
    · have eq : q anchor * h⁻¹ * (p anchor)⁻¹ = s := by rw [base]; group
      exact eq ▸ hs
    · intro i
      obtain ⟨v, hv, hi⟩ := frames i
      exact ⟨v, hv, by rw [base, hi]; group⟩
  · rintro ⟨u, _, permitted, frames⟩
    refine ⟨q anchor * u * (p anchor)⁻¹, permitted, fun i => ?_⟩
    obtain ⟨v, hv, hi⟩ := frames i
    refine ⟨v, hv, ?_⟩
    calc
      q i = q anchor * ((q anchor)⁻¹ * q i) := by simp
      _ = (q anchor * u * (p anchor)⁻¹) * p i * v := by rw [hi]; group

/-- When the two core templates coincide and their exchange is also an
allowed symmetry, it identifies each relative double coset with its inverse. -/
theorem joined_or_swap_iff (H : Subgroup G) (p q : G × G) :
    (joined ⊤ H H p q ∨ joined ⊤ H H p.swap q) ↔
      DoubleCoset.doubleCoset (relative p) H H = DoubleCoset.doubleCoset (relative q) H H ∨
      DoubleCoset.doubleCoset (relative p)⁻¹ H H = DoubleCoset.doubleCoset (relative q) H H := by
  simp only [joined_top_iff_doubleCoset, relative, Prod.fst_swap, Prod.snd_swap, mul_inv_rev, inv_inv]

end Joined

assert_kernel_only TetraStereo.Combinatorics.CoordinationFrameTransport.globalClass_eq_iff
assert_kernel_only TetraStereo.Combinatorics.CoordinationFrameTransport.joined_iff_relative_with_allowed
assert_kernel_only TetraStereo.Combinatorics.CoordinationFrameTransport.joined_top_iff_doubleCoset
assert_kernel_only TetraStereo.Combinatorics.CoordinationFrameTransport.relative_surjective
assert_kernel_only TetraStereo.Combinatorics.CoordinationFrameTransport.anchored_family_iff
assert_kernel_only TetraStereo.Combinatorics.CoordinationFrameTransport.joined_or_swap_iff

end TetraStereo.Combinatorics.CoordinationFrameTransport
