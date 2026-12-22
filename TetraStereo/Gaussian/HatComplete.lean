import TetraStereo.Gaussian.HatCompact
import TetraStereo.Gaussian.HatReadout
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Graviterra — the support metric on the arithmetic model is complete

Every tuple has a least hat support. Rank of this support gives a metric
in each finite arity. A stage diagonal constructs limits by tracking the
supports of differences as well as representatives of the tuples.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

variable {S : System} {I : Type}

theorem hat_sup (P Q : Label S I) :
    hat (P ⊔ Q) = {x | ∃ u ∈ hat P, ∃ v ∈ hat Q, u+v = x} := by
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    choose g hg k hk he using fun n w =>
      AddSubgroup.mem_sup.mp (show f n w ∈ P n ⊔ Q n from hf n w)
    have e : g + k = f := funext fun n => funext (he n)
    exact ⟨_,⟨g,hg,rfl⟩,_,⟨k,hk,rfl⟩,by rw [← map_add,e]⟩
  rintro ⟨_,⟨f,hf,rfl⟩,_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨f+g,fun n w => AddSubgroup.mem_sup.mpr ⟨_,hf n w,_,hg n w,rfl⟩,map_add _ _ _⟩

lemma cosets_sup {A : Type} [AddCommGroup A] (P Q : AddSubgroup A) :
    (cosets (P ⊔ Q) Q).range = (cosets P Q).range := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨p,hp,q,hq,he⟩ := AddSubgroup.mem_sup.mp z.property
    refine ⟨⟨p,hp⟩,?_⟩
    change QuotientAddGroup.mk' Q p = QuotientAddGroup.mk' Q z.val
    rw [← he,map_add,(show QuotientAddGroup.mk' Q q = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr hq),add_zero]
  rintro ⟨p,rfl⟩
  exact ⟨⟨p,AddSubgroup.mem_sup_left p.property⟩,rfl⟩

variable [Fintype I]

theorem dim_modular (P Q : Label S I) :
    dim (P ⊔ Q) + dim (P ⊓ Q) = dim P + dim Q := by
  apply tendsto_nhds_unique ((dim_tendsto _).add (dim_tendsto _))
  apply ((dim_tendsto _).add (dim_tendsto _)).congr
  intro n
  have he := congrArg (fun U => size (S.V n) ↥(U : AddSubgroup ((I → S.V n) ⧸ Q n)))
    (cosets_sup (P n) (Q n))
  dsimp only at he
  rw [size_cosets,size_cosets,inf_eq_right.mpr le_sup_right] at he
  change size (S.V n) (P n) + size (S.V n) (Q n) =
    size (S.V n) ↥(P n ⊔ Q n) + size (S.V n) ↥(P n ⊓ Q n)
  linarith only [he]

lemma dim_sup_le (P Q : Label S I) : dim (P ⊔ Q) ≤ dim P + dim Q :=
  (le_add_of_nonneg_right (dim_nonneg (P ⊓ Q))).trans_eq (dim_modular _ _)

theorem least_hat (x : I → Space S) :
    ∃ P : Label S I, x ∈ hat P ∧ ∀ Q, x ∈ hat Q → hat P ⊆ hat Q := by
  let A := {P : Label S I // x ∈ hat P}
  obtain ⟨P,hP,_⟩ := all_meets (fun i : A => i.val)
  refine ⟨P,?_,?_⟩
  · rw [hP]
    exact fun i => i.property
  intro Q hQ
  rw [hP]
  exact fun _ h => h ⟨Q,hQ⟩

def support (x : I → Space S) : Label S I := (least_hat x).choose

lemma support_mem (x : I → Space S) : x ∈ hat (support x) := (least_hat x).choose_spec.1

lemma support_le {x : I → Space S} {P : Label S I} (h : x ∈ hat P) :
    hat (support x) ⊆ hat P := (least_hat x).choose_spec.2 P h

lemma support_mono {x : I → Space S} {P : Label S I} (h : x ∈ hat P) :
    dim (support x) ≤ dim P := dim_mono_hat (support_le h)

lemma support_zero (x : I → Space S) : dim (support x) = 0 ↔ x = 0 := by
  have h : hat (⊥ : Label S I) ⊆ hat (support x) := by
    rw [hat_bot]
    exact singleton_subset_iff.mpr (hat_zero _)
  constructor
  · intro hd
    have e : hat (⊥ : Label S I) = hat (support x) := by
      by_contra ne
      exact (dim_strict h ne).ne ((dim_bot _ _).trans hd.symm)
    have hx := support_mem x
    rw [← e,hat_bot] at hx
    exact hx
  rintro rfl
  exact (dim_eq_hat (Subset.antisymm (support_le (hat_zero _)) h)).trans (dim_bot _ _)

lemma support_neg (x : I → Space S) : hat (support (-x)) = hat (support x) := by
  apply Subset.antisymm
  · apply support_le
    simpa only [zero_sub] using hat_sub _ (hat_zero _) (support_mem x)
  apply support_le
  simpa only [zero_sub,neg_neg] using hat_sub _ (hat_zero _) (support_mem (-x))

lemma support_add (x y : I → Space S) :
    dim (support (x+y)) ≤ dim (support x) + dim (support y) := by
  refine (support_mono (P := support x ⊔ support y) ?_).trans (dim_sup_le _ _)
  rw [hat_sup]
  exact ⟨x,support_mem x,y,support_mem y,rfl⟩

def supportMetric (S : System) (I : Type) [Fintype I] : MetricSpace (I → Space S) where
  dist x y := dim (support (x-y))
  dist_self x := (support_zero _).mpr (sub_self _)
  dist_comm x y := by
    rw [← neg_sub y x]
    exact dim_eq_hat (support_neg _)
  dist_triangle x y z := by
    have h := support_add (x-y) (y-z)
    rwa [sub_add_sub_cancel] at h
  eq_of_dist_eq_zero h := sub_eq_zero.mp ((support_zero _).mp h)

attribute [local instance] supportMetric

theorem support_closed (P : Label S I) : IsClosed (hat P) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply approx_mem
  intro ε hε
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hx ε hε
  change dim (support (x-y)) < ε at he
  exact ⟨support (x-y), (sub_le_self _ (dim_nonneg _)).trans_lt he, x-y,
    support_mem _,by rwa [sub_sub_cancel]⟩


/-- At the chosen stage k(n), every earlier difference is witnessed
by a subgroup of small rank and a representative with small residue. -/
theorem support_complete (S : System) (I : Type) [Fintype I] :
    CompleteSpace (I → Space S) := by
  apply Metric.complete_of_convergent_controlled_sequences tol tol_pos
  intro u hu
  choose f hf using fun j => vector_onto S I (u j)
  let P := fun i j => support (u i - u j)
  have good (j) : ∀ᶠ n in along S, ∀ i ∈ Finset.range (j+1),
      stage (P i j) n < tol i ∧ cost S (residue (P i j) (f i - f j)) n < tol j := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hd : dim (P i j) < tol i := hu i i j le_rfl hij
    have hm : Tiny S (residue (P i j) (f i - f j)) := by
      rw [← mem_hat,map_sub,hf,hf]
      exact support_mem _
    exact ((dim_tendsto _).eventually (gt_mem_nhds hd)).and
      (Tendsto.eventually hm (gt_mem_nhds (tol_pos j)))
  obtain ⟨k,hk,hgood⟩ := diagonal S good
  let g : Bundle S I := fun n => f (k n) n
  let Q : ℕ → Label S I := fun i n => P i (k n) n
  have bounds (i) : ∀ᶠ n in along S,
      stage (Q i) n < tol i ∧ cost S (residue (Q i) (f i - g)) n < tol (k n) := by
    filter_upwards [hgood,hk.eventually (eventually_ge_atTop i)] with n hg hn
    exact hg i (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have mem (i) : u i - vector S I g ∈ hat (Q i) := by
    rw [← hf i,← map_sub,mem_hat]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tol_zero.comp hk)
    · exact Eventually.of_forall fun _ => size_nonneg _ _
    exact (bounds i).mono fun _ h => h.2.le
  refine ⟨vector S I g,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [tol_zero.eventually (gt_mem_nhds hε)] with i hi
  exact (support_mono (mem i)).trans_lt ((le_of_tendsto (dim_tendsto (Q i))
    ((bounds i).mono fun _ h => h.1.le)).trans_lt hi)

#print axioms hat_sup
#print axioms dim_modular
#print axioms least_hat
#print axioms supportMetric
#print axioms support_closed
#print axioms support_complete

end Graviterra.Hat
