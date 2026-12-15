import TetraStereo.Combinatorics.UniversalPackingStressLocal
import TetraStereo.Combinatorics.UniversalPackingContacts
import TetraStereo.Combinatorics.UniversalPackingAzimuth

/-!
# Hemisphere independence supplies a reconstruction order

The local condition can be applied to any strictly ordered subset.
A second criterion uses the transverse angles for just one chosen axis.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

namespace Net
variable {G : Net I} {p : I → V} [Fintype I]

theorem FreeStars.independent (f : G.FreeStars p) (i : I) (d : V) (S : Set I)
    (inside : ∀ j ∈ S, G.edge i j ∧ ⟪d,p j-p i⟫_ℝ < 0) :
    LinearIndependent ℝ (fun j : S => p j.val-p i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro w e j
  let u (k : I) := if h : k ∈ S then w ⟨k,h⟩ else 0
  have support (k : I) (a : u k ≠ 0) : k ∈ S := by
    by_contra b
    exact a (dif_neg b)
  have equal : ∑ k, u k • (p k-p i) = 0 := by
    refine (Finset.sum_congr_set S (fun k => u k • (p k-p i))
      (fun k => w k • (p k.val-p i)) ?_ ?_).trans e
    · intro k hk
      simp [u,hk]
    intro k hk
    simp [u,hk]
  simpa [u,j.property] using f i d u (fun k a => inside k (support k a)) equal j.val

variable [DecidableRel G.edge]

theorem FreeStars.descend (f : G.FreeStars p) {d : V} {xs : List I}
    (lt : xs.Pairwise (fun i j => ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ)) : G.Independent p xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp lt
    refine ⟨f.independent i d {j | j ∈ G.earlier i xs} ?_,ih b⟩
    intro j hj
    obtain ⟨m,g⟩ := G.mem_earlier.mp hj
    exact ⟨g,by rw [inner_sub_right]; exact sub_neg.mpr (a j m)⟩

def Transverse (G : Net I) (p : I → V) (d : V) : Prop :=
  ∀ i j k, G.edge i j → G.edge i k → j ≠ k →
    ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ → ⟪d,p k⟫_ℝ < ⟪d,p i⟫_ℝ →
    ‖d‖^2 * ⟪p j-p i,p k-p i⟫_ℝ < ⟪d,p j-p i⟫_ℝ * ⟪d,p k-p i⟫_ℝ

omit [Fintype I] in
theorem Transverse.descend {d : V} (f : G.Transverse p d) {xs : List I}
    (lt : xs.Pairwise (fun i j => ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ)) : G.Independent p xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp lt
    refine ⟨azimuth (d:=-d) ?_ ?_,ih b⟩
    · intro j
      rw [inner_neg_left,inner_sub_right]
      exact neg_pos.mpr (sub_neg.mpr (a _ (G.mem_earlier.mp j.property).1))
    intro j k ne
    rw [norm_neg,inner_neg_left,inner_neg_left,neg_mul_neg]
    obtain ⟨m,g⟩ := G.mem_earlier.mp j.property
    obtain ⟨n,h⟩ := G.mem_earlier.mp k.property
    exact f i j.val k.val g h (fun e => ne (Subtype.ext e)) (a _ m) (a _ n)

theorem FreeStars.witness [DecidableEq I] (f : G.FreeStars p) (ip : Function.Injective p)
    (m : G.Lengths p) {R : List (Reading I)} (h : G.Covers p R)
    {U : Set (I → V)} (o : IsOpen U) (u : p ∈ U) :
    ∃ xs z, G.Witness U xs z ∧ ∀ r ∈ R, r.same p (reconstruct (G.rows xs) z) := by
  obtain ⟨_,xs,nd,full,lt⟩ := height_order ip
  exact ⟨xs,G.contact_order ip m h nd full (f.descend lt) o u⟩

assert_kernel_only FreeStars.independent
assert_kernel_only FreeStars.descend
assert_kernel_only Transverse.descend
assert_kernel_only FreeStars.witness
end Net
end
end TetraStereo.Combinatorics.Universal.Packing
