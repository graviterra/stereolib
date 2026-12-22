import TetraStereo.Gaussian.HatComplete

/-!
# Graviterra — the complete rank metric on the arithmetic table

The distances of represented subspaces are exactly ultralimits of
finite symmetric rank defects. The table is complete for this metric.
Any family closed under finite intersections and rank limits inherits
all literal meets from the whole table.
-/

noncomputable section
namespace Graviterra.Hat

open Set Filter Function
open scoped Topology

variable {S : System} {I : Type}

def gap (X Y : Set (I → Space S)) : ℝ := rank X + rank Y - 2 * rank (X ∩ Y)

def stageGap (P Q : Label S I) (n : ℕ) : ℝ :=
  stage P n + stage Q n - 2 * stage (P ⊓ Q) n

abbrev Object (S : System) (I : Type) := {X : Set (I → Space S) // Named X}

def object (P : Label S I) : Object S I := ⟨hat P, P, rfl⟩

lemma object_onto (X : Object S I) : ∃ P : Label S I, object P = X := by
  obtain ⟨P,hP⟩ := X.property
  exact ⟨P,Subtype.ext hP⟩

variable [Fintype I]

theorem gap_hat (P Q : Label S I) :
    gap (hat P) (hat Q) = dim P + dim Q - 2 * dim (P ⊓ Q) := by
  rw [gap,← hat_inf,rank_hat,rank_hat,rank_hat]

theorem gap_limit (P Q : Label S I) :
    Tendsto (stageGap P Q) (along S) (𝓝 (gap (hat P) (hat Q))) := by
  rw [gap_hat]
  exact ((dim_tendsto P).add (dim_tendsto Q)).sub
    (tendsto_const_nhds.mul (dim_tendsto (P ⊓ Q)))

lemma gap_zero {X Y : Set (I → Space S)} (hx : Named X) (hy : Named Y) :
    gap X Y = 0 ↔ X = Y := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  constructor
  · intro h
    rw [gap_hat] at h
    have h₁ : dim (P ⊓ Q) ≤ dim P := dim_mono inf_le_left
    have h₂ : dim (P ⊓ Q) ≤ dim Q := dim_mono inf_le_right
    apply Subset.antisymm
    · rw [hat_subset]
      linarith only [h,h₁,h₂]
    rw [hat_subset,inf_comm]
    linarith only [h,h₁,h₂]
  intro h
  rw [h,gap,inter_self]
  ring

lemma gap_triangle {X Y Z : Set (I → Space S)} (hx : Named X) (hy : Named Y)
    (hz : Named Z) : gap X Z ≤ gap X Y + gap Y Z := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  obtain ⟨R,rfl⟩ := hz
  have h := dim_modular (P ⊓ Q) (Q ⊓ R)
  have h₁ : dim ((P ⊓ Q) ⊔ (Q ⊓ R)) ≤ dim Q :=
    dim_mono (sup_le inf_le_right inf_le_left)
  have h₂ : dim ((P ⊓ Q) ⊓ (Q ⊓ R)) ≤ dim (P ⊓ R) :=
    dim_mono (inf_le_inf (inf_le_left) (inf_le_right))
  rw [gap_hat,gap_hat,gap_hat]
  linarith only [h,h₁,h₂]

def rankMetric (S : System) (I : Type) [Fintype I] : MetricSpace (Object S I) where
  dist X Y := gap X.val Y.val
  dist_self X := (gap_zero X.property X.property).mpr rfl
  dist_comm X Y := by unfold gap; rw [inter_comm,add_comm]
  dist_triangle X Y Z := gap_triangle X.property Y.property Z.property
  eq_of_dist_eq_zero {X Y} h := Subtype.ext ((gap_zero X.property Y.property).mp h)

attribute [local instance] rankMetric

theorem rank_complete (S : System) (I : Type) [Fintype I] : CompleteSpace (Object S I) := by
  apply Metric.complete_of_convergent_controlled_sequences tol tol_pos
  intro u hu
  choose P hp using fun j => object_onto (u j)
  have good (j) : ∀ᶠ n in along S, ∀ i ∈ Finset.range (j+1),
      stageGap (P i) (P j) n < tol i := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have h := hu i i j le_rfl (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [← hp,← hp] at h
    exact (gap_limit _ _).eventually (gt_mem_nhds h)
  obtain ⟨k,hk,hgood⟩ := diagonal S good
  let L : Label S I := fun n => P (k n) n
  have near (i) : gap (hat (P i)) (hat L) ≤ tol i := by
    apply le_of_tendsto (gap_limit _ _)
    filter_upwards [hgood,hk.eventually (eventually_ge_atTop i)] with n hh hn
    exact (hh i (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).le
  refine ⟨object L,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [tol_zero.eventually (gt_mem_nhds hε)] with i hi
  rw [← hp]
  exact (near i).trans_lt hi


/-- A rank-closed subdiagram, with the finite-arity sort fixed. -/
def RankClosed (D : Set (Set (I → Space S))) : Prop :=
  ∀ L : Label S I, (∀ ε : ℝ, 0 < ε → ∃ P : Label S I,
    hat P ∈ D ∧ gap (hat P) (hat L) < ε) → hat L ∈ D

lemma closed_rank {D : Set (Set (I → Space S))}
    (h : IsClosed {X : Object S I | X.val ∈ D}) : RankClosed D := by
  intro L hl
  have hm : object L ∈ closure {X : Object S I | X.val ∈ D} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨P,hp,he⟩ := hl ε hε
    exact ⟨object P,hp,by rw [dist_comm]; exact he⟩
  rw [h.closure_eq] at hm
  exact hm

theorem closed_meet {J : Type} {D : Set (Set (I → Space S))}
    (h : RankClosed D) (X : J → Set (I → Space S)) (hx : ∀ i, Named (X i))
    (hf : ∀ t : Finset J, {v | ∀ i ∈ t, v ∈ X i} ∈ D) :
    {v | ∀ i, v ∈ X i} ∈ D := by
  choose P hp using hx
  obtain ⟨L,hL,hb⟩ := all_meets P
  obtain ⟨b,s,_,hl,hs,_⟩ := near_inf P
  have he : {v | ∀ i, v ∈ X i} = hat L := by rw [hL]; simp only [hp]
  rw [he]
  apply h
  intro ε hε
  obtain ⟨j,hj⟩ := (tol_zero.eventually (gt_mem_nhds hε)).exists
  have hle : hat L ⊆ hat ((s j).inf P) := by
    rw [hL,hat_finite]
    exact fun _ hu i _ => hu i
  refine ⟨(s j).inf P,?_,?_⟩
  · rw [hat_finite]
    simp only [hp]
    exact hf (s j)
  rw [gap,inter_eq_self_of_subset_right hle,rank_hat,rank_hat]
  linarith only [hb b hl,hs j,show tol j < ε from hj]

#print axioms gap_limit
#print axioms rankMetric
#print axioms rank_complete
#print axioms closed_rank
#print axioms closed_meet

end Graviterra.Hat
