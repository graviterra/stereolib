import TetraStereo.Gaussian.PrimaryIndependent

/-!
# Graviterra — compression with arbitrary mixtures of coefficient dimensions

The invariant predicate can have different numbers of old and new
equations on different pieces. Each pair counts separately. The
coefficient rows need not be the same across pieces, nor must the masses
be equal. Only the two dimensions are used, so any number of pieces with
the same two dimensions can be grouped before applying the result.
-/

noncomputable section
namespace Graviterra.Primary.Minimum
open Module
variable {B K I J : Type*} [Field B] [Field K] [Algebra B K] [Fintype I] [Fintype J]

/-- One representative for each nonempty pair of dimensions. -/
structure Rows (a : I → K) (B J : Type*) [Field B] [Algebra B K] [Fintype J] where
  old : Submodule B (J → I → B)
  new : Submodule K (J → K)
  maps : ∀ v ∈ old, compress a v ∈ new

namespace Rows
variable {a : I → K} (q : Rows a B J)

def oldFree : ℝ := (Fintype.card I : ℝ) * Fintype.card J - finrank B q.old
def newFree : ℝ := (Fintype.card J : ℝ) - finrank K q.new

theorem free_bound (ha : LinearIndependent B a) :
    (Fintype.card I : ℝ) * q.newFree ≤ q.oldFree := by
  have he : (finrank B q.old : ℝ) ≤ (Fintype.card I : ℝ) * finrank K q.new :=
    by exact_mod_cast equations a ha q.old q.new q.maps
  unfold newFree oldFree
  linarith

theorem weighted {τ : Type*} (t : Finset τ) (ρ : τ → Rows a B J) (m : τ → ℝ)
    (ha : LinearIndependent B a) (hm : ∀ i ∈ t, 0 ≤ m i) :
    (Fintype.card I : ℝ) * ∑ i ∈ t, (ρ i).newFree * m i ≤
      ∑ i ∈ t, (ρ i).oldFree * m i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((ρ i).free_bound ha) (hm i hi)

theorem series {τ : Type*} (ρ : τ → Rows a B J) (m : τ → ℝ)
    (ha : LinearIndependent B a) (hm : ∀ i, 0 ≤ m i) {x y : ℝ}
    (hx : HasSum (fun i => (ρ i).oldFree * m i) x)
    (hy : HasSum (fun i => (ρ i).newFree * m i) y) :
    (Fintype.card I : ℝ) * y ≤ x := by
  exact le_of_tendsto_of_tendsto' ((show Filter.Tendsto _ _ _ from hy).const_mul
    (Fintype.card I : ℝ)) hx (fun t => weighted t ρ m ha (fun _ _ => hm _))

end Rows

/-- A finite profile indexed by the two dimensions of the equation
spaces, allowing a different mass on each pair. Empty pairs are omitted. -/
structure Mixture (a : I → K) (B J : Type*) [Field B] [Algebra B K] [Fintype J] (M C : ℝ) where
  n : ℕ
  row : Fin n → Rows a B J
  mass : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  old : M = ∑ i, (row i).oldFree * mass i
  new : C = ∑ i, (row i).newFree * mass i

variable {L G : Type*} [CompleteLattice L]

structure Mixed (a : I → K) (B J : Type*) [Field B] [Algebra B K] [Fintype J]
    (action : G → L ≃o L) (M C : L → ℝ) where
  modular : ∀ x y, M (x ⊔ y) + M (x ⊓ y) = M x + M y
  super : ∀ x y, C x + C y ≤ C (x ⊔ y) + C (x ⊓ y)
  contM : ContinuousOrder M
  contC : ContinuousOrder C
  nonneg : ∀ x, 0 ≤ M x
  upper : ∃ u, ∀ x, C x ≤ u
  fixedM : ∀ g x, M (action g x) = M x
  fixedC : ∀ g x, C (action g x) = C x
  coeff : ∀ x, (∀ g, action g x = x) → Mixture a B J (M x) (C x)

theorem Mixed.bound {a : I → K} {action : G → L ≃o L} {M C : L → ℝ}
    (d : Mixed a B J action M C) (ha : LinearIndependent B a)
    (r : L → ℝ) (hr : StrictMono r) :
    ∀ x, (Fintype.card I : ℝ) * C x ≤ M x := by
  let s : ℝ := Fintype.card I
  have hs : 0 ≤ s := by unfold s; positivity
  let F := fun x => M x - s * C x
  have hb : BddBelow (Set.range F) := by
    obtain ⟨u, hu⟩ := d.upper
    refine ⟨-s*u, ?_⟩
    rintro _ ⟨x, rfl⟩
    unfold F
    linarith [d.nonneg x, mul_le_mul_of_nonneg_left (hu x) hs]
  have hc : ContinuousOrder F :=
    { up := fun u h => (d.contM.up u h).sub ((d.contC.up u h).const_mul s)
      down := fun u h => (d.contM.down u h).sub ((d.contC.down u h).const_mul s) }
  have hsub (x y : L) : F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y := by
    unfold F
    linarith [d.modular x y, mul_le_mul_of_nonneg_left (d.super x y) hs]
  have hpres (g : G) (x : L) : F (action g x) = F x := by
    simp only [F, d.fixedM, d.fixedC]
  have hinv (x : L) (hx : ∀ g, action g x = x) : 0 ≤ F x := by
    let H := d.coeff x hx
    apply sub_nonneg.mpr
    change (Fintype.card I : ℝ) * C x ≤ M x
    apply ((congrArg (fun z => (Fintype.card I:ℝ) * z) H.new).trans_le)
    apply le_trans _ H.old.symm.le
    exact Rows.weighted _ H.row H.mass ha (fun i _ => H.nonneg i)
  exact fun x => sub_nonneg.mp (invariant_test action F r hr hb hc hsub hpres hinv x)

end Graviterra.Primary.Minimum

#print axioms Graviterra.Primary.Minimum.Rows.weighted
#print axioms Graviterra.Primary.Minimum.Rows.series
#print axioms Graviterra.Primary.Minimum.Mixed.bound
