import TetraStereo.Gaussian.ColumnMinimumTransport

/-!
# Graviterra — a rank Fitting decomposition in the closed arithmetic lattice

Iterate image from the top and inverse image from zero. A two-index
rank-nullity identity suffices, so no complementability of arbitrary
labels and no rank limit of operator graphs is assumed. The stable
image and the join of the kernels are complementary distinguished
subspaces. The operator is injective on the former and has no nonzero
fixed point on the latter.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set Filter Topology
variable {S : Hat.System} {I : Type} {A : Arity S I}
  {t : (I → Space S) →+ (I → Space S)} {P Q : Set (I → Space S)}

structure Iteration (A : Arity S I) (t : (I → Space S) →+ (I → Space S)) : Prop where
  map : Transport A t
  bot : A.has {0}
  fixed : Named {v | t v = v}

lemma zero_rank (S : Hat.System) (I : Type) [Fintype I] :
    rank ({0} : Set (I → Space S)) = 0 := by rw [← hat_bot,rank_hat,dim_bot]

lemma trivial_of_rank [Fintype I] (hp : Named P) (h : rank P = 0) : P = {0} := by
  by_contra e
  have hz : Named ({0} : Set (I → Space S)) := ⟨_,hat_bot S I⟩
  exact (strict hz hp (singleton_subset_iff.mpr (zero hp)) (Ne.symm e)).ne
    ((zero_rank S I).trans h.symm)

lemma sub (hp : Named P) {u v} (hu : u ∈ P) (hv : v ∈ P) : u - v ∈ P := by
  obtain ⟨B,rfl⟩ := hp
  exact hat_sub _ hu hv

namespace Iteration
variable (H : Iteration A t)

def images : ℕ → Cell A
  | 0 => ⟨univ,A.full⟩
  | n+1 => ⟨_,H.map.push (images n).old⟩

def kernels : ℕ → Cell A
  | 0 => ⟨{0},H.bot⟩
  | n+1 => ⟨_,H.map.pull (kernels n).old⟩

theorem images_succ (n : ℕ) : (H.images (n+1)).val = t '' (H.images n).val := rfl
theorem kernels_succ (n : ℕ) : (H.kernels (n+1)).val = t ⁻¹' (H.kernels n).val := rfl

theorem decreasing : Antitone H.images := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact subset_univ _
  | succ n ih => exact image_mono ih

theorem increasing : Monotone H.kernels := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact singleton_subset_iff.mpr (zero (H.kernels 1).named)
  | succ n ih => exact preimage_mono ih

theorem stable (n : ℕ) : MapsTo t (H.kernels n).val (H.kernels n).val := by
  intro v hv
  exact H.increasing (Nat.le_succ n) hv

theorem trivial (n : ℕ) :
    (H.kernels n).val ∩ {v | t v = v} = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨zero (H.kernels n).named,t.map_zero⟩)
  intro v hv
  have e : t v = v := hv.2
  have a := hv.1
  clear hv
  induction n with
  | zero => exact a
  | succ n ih => exact ih (e ▸ (show t v ∈ (H.kernels n).val from a))

variable [Fintype I]

include H in
theorem step (P Q : Set (I → Space S)) (hp : Named P) (hq : Named Q) :
    rank (P ∩ t ⁻¹' Q) + rank (t '' P) = rank (t '' P ∩ Q) + rank P := by
  have h := H.map.nullity (cap hp (H.map.preimage hq))
  have e : t '' (P ∩ t ⁻¹' Q) = t '' P ∩ Q := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨_,hw.1,rfl⟩,hw.2⟩
    rintro ⟨⟨w,hw,rfl⟩,g⟩
    exact ⟨w,⟨hw,g⟩,rfl⟩
  have z : {x ∈ P ∩ t ⁻¹' Q | t x = 0} = {x ∈ P | t x = 0} := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,show t x ∈ Q from h.2.symm ▸ zero hq⟩,h.2⟩⟩
  rw [e,z] at h
  linarith only [h,H.map.nullity hp]

theorem balance (m n : ℕ) :
    rank ((H.images m).val ∩ (H.kernels n).val) + (H.images (m+n)).size = (H.images m).size := by
  induction n generalizing m with
  | zero =>
    have e : (H.images m).val ∩ (H.kernels 0).val = {0} :=
      inter_eq_self_of_subset_right (singleton_subset_iff.mpr (zero (H.images m).named))
    rw [e,zero_rank,zero_add,Nat.add_zero]
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega]
    have e := H.step _ _ (H.images m).named (H.kernels n).named
    rw [← images_succ,← kernels_succ] at e
    have b := ih (m+1)
    unfold Cell.size at *
    linarith only [b,e]

theorem finite (n : ℕ) :
    (H.kernels n).size + (H.images n).size = rank (univ : Set (I → Space S)) := by
  have e := H.balance 0 n
  rw [Nat.zero_add,show (H.images 0).val = univ from rfl,univ_inter] at e
  exact e

end Iteration
end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.Iteration.trivial
#print axioms Graviterra.ColumnMinimum.Iteration.balance
#print axioms Graviterra.ColumnMinimum.Iteration.finite
