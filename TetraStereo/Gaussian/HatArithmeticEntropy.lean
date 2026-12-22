import TetraStereo.Gaussian.HatComplete

/-!
# Graviterra — the entropy metric on finite tuples

Measure a representative by the normalized logarithm of the size of its
attained image. The limit descends to the arithmetic quotient. This metric
is complete and every arithmetic predicate is closed. The largest distance
from one predicate to another is attained and equals the rank of the first
minus the rank of their intersection. The construction does not require
a scalar field or a presentation of the finite alphabets.
-/

noncomputable section
namespace Graviterra.Hat.Entropy

open Set Filter Function
open scoped Topology

variable {S : System} {I : Type} [Fintype I]

def amount (f : Bundle S I) := limUnder (along S) (cost S f)

lemma converges (f : Bundle S I) : Tendsto (cost S f) (along S) (𝓝 (amount f)) := by
  apply bounded_limit S (b := Fintype.card I) (fun _ => size_nonneg _ _)
  intro n
  exact (size_le (S.V n) (Nat.card_le_card_of_injective _
    (Subtype.val_injective (p := (· ∈ range (f n)))))).trans_eq (size_power _ _)

lemma compare {f g : Bundle S I} (h : vector S I f = vector S I g) :
    amount f ≤ amount g := by
  have hd := (vector_zero (f-g)).mp (by rw [map_sub,h,sub_self])
  have hu := (converges g).add hd
  rw [add_zero] at hu
  apply le_of_tendsto_of_tendsto' (converges f) hu
  intro n
  refine size_pair _ _ _ _ (fun x y e t => ?_)
  change f n x - g n x = f n y - g n y at t
  rw [e] at t
  simpa only [sub_add_cancel] using congrArg (· + g n y) t

def length (x : I → Space S) := amount (vector_onto S I x).choose

lemma length_vector (f : Bundle S I) : length (vector S I f) = amount f :=
  le_antisymm (compare (vector_onto S I _).choose_spec)
    (compare (vector_onto S I _).choose_spec.symm)

theorem limit (f : Bundle S I) :
    Tendsto (cost S f) (along S) (𝓝 (length (vector S I f))) := by
  rw [length_vector]
  exact converges f

theorem zero_iff (x : I → Space S) : length x = 0 ↔ x = 0 := by
  obtain ⟨f,rfl⟩ := vector_onto S I x
  rw [vector_zero]
  exact ⟨fun h => by simpa only [Tiny,h] using limit f,
    fun h => tendsto_nhds_unique (limit f) h⟩

lemma length_sub (x y : I → Space S) : length (x-y) ≤ length (y-x) := by
  obtain ⟨f,rfl⟩ := vector_onto S I x
  obtain ⟨g,rfl⟩ := vector_onto S I y
  rw [← map_sub,← map_sub]
  apply le_of_tendsto_of_tendsto' (limit _) (limit _)
  intro n
  refine size_observe _ _ _ (fun a b he => ?_)
  change g n a - f n a = g n b - f n b at he
  change f n a - g n a = f n b - g n b
  rw [← neg_sub,he,neg_sub]

theorem length_add (x y : I → Space S) : length (x+y) ≤ length x + length y := by
  obtain ⟨f,rfl⟩ := vector_onto S I x
  obtain ⟨g,rfl⟩ := vector_onto S I y
  rw [← map_add]
  exact le_of_tendsto_of_tendsto' (limit _) ((limit _).add (limit _))
    (fun _ => size_pair _ _ _ _ fun _ _ h e => congrArg₂ (· + ·) h e)

def metric (S : System) (I : Type) [Fintype I] : MetricSpace (I → Space S) where
  dist x y := length (x-y)
  dist_self x := (zero_iff _).mpr (sub_self _)
  dist_comm x y := le_antisymm (length_sub _ _) (length_sub _ _)
  dist_triangle x y z := by
    have h := length_add (x-y) (y-z)
    rwa [sub_add_sub_cancel] at h
  eq_of_dist_eq_zero h := sub_eq_zero.mp ((zero_iff _).mp h)

attribute [local instance] metric

lemma lower (Q : Label S I) (f g : Bundle S I) (hg : ∀ n w, g n w ∈ Q n) (n : ℕ) :
    cost S (residue Q f) n ≤ cost S (f-g) n := by
  refine size_observe _ _ _ (fun x y he => ?_)
  apply (residue_eq Q f n _ _).mpr
  change f n x - g n x = f n y - g n y at he
  rw [show f n x - f n y = g n x - g n y by
    rw [sub_eq_sub_iff_add_eq_add] at *
    exact he.trans (add_comm ..)]
  exact (Q n).sub_mem (hg n x) (hg n y)

theorem closed (P : Label S I) : IsClosed (hat P) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨f,rfl⟩ := vector_onto S I x
  apply (mem_hat P f).mpr
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le (size_nonneg _ _)),?_⟩
  intro ε hε
  obtain ⟨_,⟨g,hg,rfl⟩,he⟩ := Metric.mem_closure_iff.mp hx ε hε
  change length (vector S I f - vector S I g) < ε at he
  rw [← map_sub] at he
  exact ((limit _).eventually (gt_mem_nhds he)).mono (fun n h => (lower P f g hg n).trans_lt h)

theorem directed_distance (P Q : Label S I) :
    (∀ x ∈ hat P, ∃ y ∈ hat Q, dist x y ≤ dim P - dim (P ⊓ Q)) ∧
    ∃ x ∈ hat P, ∀ y ∈ hat Q, dim P - dim (P ⊓ Q) ≤ dist x y := by
  have hs : Tendsto (spread P Q) (along S) (𝓝 (dim P - dim (P ⊓ Q))) :=
    (dim_tendsto P).sub (dim_tendsto (P ⊓ Q))
  constructor
  · rintro _ ⟨f,hf,rfl⟩
    let pick (n) := surjInv (QuotientAddGroup.mk'_surjective (Q n))
    let g : Bundle S I := fun n w => pick n (residue Q f n w)
    refine ⟨vector S I (f-g),⟨f-g,?_,rfl⟩,?_⟩
    · intro n w
      change f n w - g n w ∈ Q n
      exact QuotientAddGroup.eq_iff_sub_mem.mp
        (rightInverse_surjInv (QuotientAddGroup.mk'_surjective (Q n)) (residue Q f n w)).symm
    change length (vector S I f - vector S I (f-g)) ≤ _
    rw [map_sub,sub_sub_cancel]
    apply le_of_tendsto_of_tendsto' (limit _) hs
    intro n
    exact (size_observe _ (g n) (residue Q f n)
      (fun _ _ he => congrArg (pick n) he)).trans (cost_upper Q n (hf n))
  obtain ⟨f,hf,h⟩ := enumerate P
  refine ⟨_,⟨f,hf,rfl⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  change _ ≤ length (vector S I f - vector S I g)
  rw [← map_sub]
  apply le_of_tendsto_of_tendsto hs (limit _)
  exact h.mono fun n hn => (cost_equal Q n hn).symm.trans_le (lower Q f g hg n)

theorem complete (S : System) (I : Type) [Fintype I] : CompleteSpace (I → Space S) := by
  apply Metric.complete_of_convergent_controlled_sequences tol tol_pos
  intro u hu
  choose f hf using fun j => vector_onto S I (u j)
  have good (j) : ∀ᶠ n in along S, ∀ i ∈ Finset.range (j+1),
      cost S (f i - f j) n < tol i := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have ht := limit (f i - f j)
    rw [map_sub,hf,hf] at ht
    exact ht.eventually (gt_mem_nhds (hu i i j le_rfl (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
  obtain ⟨k,hk,hgood⟩ := diagonal S good
  let g : Bundle S I := fun n => f (k n) n
  refine ⟨vector S I g,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [tol_zero.eventually (gt_mem_nhds hε)] with i hi
  change length (u i - vector S I g) < ε
  rw [← hf,← map_sub]
  refine lt_of_le_of_lt (le_of_tendsto (limit _) ?_) hi
  filter_upwards [hgood,hk.eventually (eventually_ge_atTop i)] with n hg hn
  exact (hg i (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).le

#print axioms length_vector
#print axioms metric
#print axioms closed
#print axioms directed_distance
#print axioms complete

end Graviterra.Hat.Entropy
