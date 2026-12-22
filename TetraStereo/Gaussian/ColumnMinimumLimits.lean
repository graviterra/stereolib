import TetraStereo.Gaussian.ColumnMinimumLattice
import TetraStereo.Gaussian.PrimaryMinimum
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Graviterra — chain continuity on an old arity

On a chain, symmetric rank distance equals the absolute difference of
ranks. Completeness of the arithmetic rank metric and rank closure of
the arity therefore give an old limit. The estimate for intersection
with a fixed target identifies this limit with the lattice extremum.
This proof never identifies a countable join with an algebraic union.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set Filter Topology Primary.Minimum
attribute [local instance] Hat.rankMetric Hat.rank_complete
variable {S : Hat.System} {I : Type} [Fintype I] {P Q B : Set (I → Space S)}

theorem loss (hp : Named P) (hq : Named Q) (hb : Named B) :
    rank (P ∩ B) - rank (Q ∩ B) ≤ gap P Q := by
  have a := modular (cap hp hb) (cap hp hq)
  have b := mono (sum (cap hp hb) (cap hp hq)) hp (by
    rintro _ ⟨_,hu,_,hv,rfl⟩
    exact add hp hu.1 hv.1)
  have c := mono (cap (cap hp hb) (cap hp hq)) (cap hq hb)
    (fun _ e => ⟨e.2.2,e.1.2⟩)
  unfold gap
  linarith only [a,b,c,mono (cap hp hq) hq inter_subset_right]

theorem rank_dist (hp : Named P) (hq : Named Q) (hb : Named B) :
    dist (rank (P ∩ B)) (rank (Q ∩ B)) ≤ gap P Q := by
  rw [Real.dist_eq]
  have h := loss hq hp hb
  rw [gap,inter_comm Q P,add_comm (rank Q)] at h
  exact abs_sub_le_iff.mpr ⟨loss hp hq hb,h⟩

namespace Cell
variable {A : Arity S I}

def embed (x : Cell A) : Hat.Object S I := ⟨x.val,x.named⟩

lemma dist_le {x y : Cell A} (h : x ≤ y) :
    dist x.embed y.embed = dist x.size y.size := by
  change gap x.val y.val = _
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (strict_size.monotone h)),
    gap,inter_eq_self_of_subset_left h]
  unfold size
  ring

def contact (B : Set (I → Space S)) (x : Cell A) := rank (x.val ∩ B)

theorem contact_limit {u : ℕ → Cell A} {z : Cell A} (hb : Named B)
    (h : Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed)) :
    Tendsto (fun n => contact B (u n)) atTop (𝓝 (contact B z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp h)
  exact fun n => rank_dist (u n).named z.named hb

theorem size_limit {u : ℕ → Cell A} {z : Cell A}
    (h : Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed)) :
    Tendsto (fun n => (u n).size) atTop (𝓝 z.size) := by
  simpa only [contact,inter_univ,size] using contact_limit (A.named A.full) h

lemma below_of_contact {x y : Cell A} (h : rank (x.val ∩ y.val) = x.size) : x ≤ y := by
  have e : x.val ∩ y.val = x.val := by
    by_contra ne
    exact (strict (cap x.named y.named) x.named inter_subset_left ne).ne h
  exact fun _ hx => (e.symm.subset hx).2

theorem lower {u : ℕ → Cell A} {z y : Cell A}
    (h : Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed))
    (e : ∀ᶠ n in atTop, y ≤ u n) : y ≤ z := by
  apply below_of_contact
  rw [inter_comm]
  exact tendsto_nhds_unique_of_eventuallyEq (contact_limit y.named h)
    tendsto_const_nhds (e.mono (fun _ h' => congrArg rank (inter_eq_self_of_subset_right h')))

theorem upper {u : ℕ → Cell A} {z y : Cell A}
    (h : Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed))
    (e : ∀ᶠ n in atTop, u n ≤ y) : z ≤ y := by
  apply below_of_contact
  exact tendsto_nhds_unique_of_eventuallyEq (contact_limit y.named h) (size_limit h)
    (e.mono (fun _ h' => congrArg rank (inter_eq_self_of_subset_left h')))

theorem converges (u : ℕ → Cell A) (chain : ∀ i j, u i ≤ u j ∨ u j ≤ u i)
    (h : CauchySeq (fun n => (u n).size)) :
    ∃ z : Cell A, Tendsto (fun n => (u n).embed) atTop (𝓝 z.embed) := by
  have c : CauchySeq (fun n => (u n).embed) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp h ε he
    refine ⟨k,fun i hi j hj => ?_⟩
    rcases chain i j with a|a
    · exact (dist_le a).trans_lt (hk i hi j hj)
    exact (dist_comm _ _).trans_lt ((dist_le a).trans_lt (hk j hj i hi))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete c
  have old : A.has v.val := by
    apply A.closed v.property
    intro ε he
    obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hv ε he).exists
    exact ⟨_,(u i).old,(dist_comm v (u i).embed).trans_lt hi⟩
  exact ⟨⟨_,old⟩,hv⟩

theorem up_limit (u : ℕ → Cell A) (hu : Monotone u) :
    Tendsto (fun n => (u n).embed) atTop (𝓝 (⨆ n, u n).embed) := by
  have h : Monotone (fun n => (u n).size) := strict_size.monotone.comp hu
  have b : BddAbove (range (fun n => (u n).size)) :=
    ⟨size (⊤ : Cell A),by rintro _ ⟨i,rfl⟩; exact strict_size.monotone le_top⟩
  obtain ⟨z,hz⟩ := converges u (fun i j => (le_total i j).imp (fun h => hu h) (fun h => hu h))
    (tendsto_atTop_ciSup h b).cauchySeq
  have eq : (⨆ n, u n) = z := le_antisymm
    (iSup_le fun i => lower hz ((eventually_ge_atTop i).mono fun _ hi => hu hi))
    (upper hz (Eventually.of_forall fun i => le_iSup u i))
  rwa [eq]

theorem down_limit (u : ℕ → Cell A) (hu : Antitone u) :
    Tendsto (fun n => (u n).embed) atTop (𝓝 (⨅ n, u n).embed) := by
  have h : Antitone (fun n => (u n).size) := fun _ _ le => strict_size.monotone (hu le)
  have b : BddBelow (range (fun n => (u n).size)) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact nonneg (u i).named⟩
  obtain ⟨z,hz⟩ := converges u (fun i j => (le_total j i).imp (fun h => hu h) (fun h => hu h))
    (tendsto_atTop_ciInf h b).cauchySeq
  have eq : (⨅ n, u n) = z := le_antisymm
    (lower hz (Eventually.of_forall fun i => iInf_le u i))
    (le_iInf fun i => upper hz ((eventually_ge_atTop i).mono fun _ hi => hu hi))
  rwa [eq]

theorem continuous_size : ContinuousOrder (size (A := A)) :=
  ⟨fun _ hu => size_limit (up_limit _ hu),fun _ hu => size_limit (down_limit _ hu)⟩

theorem continuous_contact (hb : Named B) : ContinuousOrder (contact (A := A) B) :=
  ⟨fun _ hu => contact_limit hb (up_limit _ hu),fun _ hu => contact_limit hb (down_limit _ hu)⟩

end Cell
end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.rank_dist
#print axioms Graviterra.ColumnMinimum.Cell.up_limit
#print axioms Graviterra.ColumnMinimum.Cell.down_limit
#print axioms Graviterra.ColumnMinimum.Cell.continuous_size
#print axioms Graviterra.ColumnMinimum.Cell.continuous_contact
