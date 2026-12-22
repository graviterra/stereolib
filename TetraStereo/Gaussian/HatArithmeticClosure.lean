import TetraStereo.Gaussian.HatArithmeticEntropy

/-!
# Graviterra — closing a union of arithmetic predicates

Inside any additive subgroup take all arithmetic predicates it contains.
Their union has arithmetic closure in the entropy metric. A countable
sequence of finite sums suffices to approximate the closure in directed
distance, even when the original union has uncountable cardinality.
-/

noncomputable section
namespace Graviterra.Hat.Entropy

open Set Filter Function
open scoped Topology
attribute [local instance] metric

variable {S : System} {I : Type} [Fintype I] (X : AddSubgroup (I → Space S))

def fits (P : Label S I) := hat P ⊆ (X : Set (I → Space S))

omit [Fintype I] in
lemma fits_zero : fits X ⊥ := by
  unfold fits
  rw [hat_bot]
  exact singleton_subset_iff.mpr X.zero_mem

omit [Fintype I] in
lemma fits_sup {P Q : Label S I} (h : fits X P) (k : fits X Q) : fits X (P ⊔ Q) := by
  unfold fits
  rw [hat_sup]
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact X.add_mem (h hu) (k hv)

lemma near_sup :
    ∃ r : ℝ, ∃ P : ℕ → Label S I, Monotone P ∧ (∀ j, fits X (P j)) ∧
      (∀ Q, fits X Q → dim Q ≤ r) ∧ ∀ j, r - tol j < dim (P j) := by
  classical
  let A := {P : Label S I // fits X P}
  letI : Nonempty A := ⟨⟨⊥,fits_zero X⟩⟩
  let f := fun a : A => dim a.val
  let r := ⨆ a, f a
  have hb : BddAbove (range f) := ⟨Fintype.card I,by rintro _ ⟨_,rfl⟩; exact dim_bound _⟩
  choose a ha using fun j => exists_lt_of_lt_ciSup (f := f)
    (show r - tol j < r from sub_lt_self _ (tol_pos j))
  let b := fun j => (a j).val
  let P := fun j => (Finset.range (j+1)).sup b
  have h (s : Finset ℕ) : fits X (s.sup b) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fits_zero X
    | @insert j s hj ih =>
      rw [Finset.sup_insert]
      exact fits_sup X (a j).property ih
  refine ⟨r,P,?_,fun _ => h _,fun Q hQ => le_ciSup hb ⟨Q,hQ⟩,fun j => ?_⟩
  · intro i j hij
    exact Finset.sup_le fun k hk => Finset.le_sup
      (Finset.range_mono (Nat.add_le_add_right hij 1) hk)
  exact (ha j).trans_le (dim_mono (Finset.le_sup (f := b)
    (Finset.mem_range.mpr (Nat.lt_succ_self j))))

theorem envelope :
    ∃ L : Label S I, (∀ Q, fits X Q → hat Q ⊆ hat L) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Q, fits X Q ∧ dim L - dim Q < ε := by
  obtain ⟨r,P,hm,hp,hr,ht⟩ := near_sup X
  have good (j) : ∀ᶠ n in along S, stage (P j) n < r + tol j :=
    (dim_tendsto (P j)).eventually (gt_mem_nhds
      ((hr _ (hp j)).trans_lt (lt_add_of_pos_right _ (tol_pos j))))
  obtain ⟨k,hk,h⟩ := diagonal S good
  let L : Label S I := fun n => P (k n) n
  have hL : dim L ≤ r := by
    have hlim := (tendsto_const_nhds (x := r)).add (tol_zero.comp hk)
    rw [add_zero] at hlim
    exact le_of_tendsto_of_tendsto (dim_tendsto L) hlim (h.mono fun _ e => e.le)
  have hi (j) : hat (P j) ⊆ hat L :=
    hat_mono_eventually ((hk.eventually (eventually_ge_atTop j)).mono fun n e => hm e n)
  refine ⟨L,?_,?_⟩
  · intro Q hQ
    apply hat_le_of_dim
    apply le_antisymm _ (dim_mono inf_le_left)
    have b (j) : dim Q ≤ dim (Q ⊓ L) + tol j := by
      have he : dim (Q ⊓ P j) ≤ dim (Q ⊓ L) := by
        apply dim_mono_hat
        rw [hat_inf,hat_inf]
        exact fun _ hx => ⟨hx.1,hi j hx.2⟩
      linarith only [he,dim_modular Q (P j),hr _ (fits_sup X hQ (hp j)),ht j]
    have e := (tendsto_const_nhds (x := dim (Q ⊓ L))).add tol_zero
    rw [add_zero] at e
    exact ge_of_tendsto' e b
  intro ε hε
  obtain ⟨j,hj⟩ := (tol_zero.eventually (gt_mem_nhds hε)).exists
  exact ⟨P j,hp j,by linarith only [hL,ht j,hj]⟩

def unionInside : Set (I → Space S) := {x | ∃ P : Label S I, fits X P ∧ x ∈ hat P}

theorem union_closed : Named (closure (unionInside X)) := by
  obtain ⟨L,h,hε⟩ := envelope X
  refine ⟨L,Set.Subset.antisymm ?_ (closure_minimal ?_ (closed L))⟩
  · intro x hx
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨Q,hQ,he'⟩ := hε ε he
    obtain ⟨y,hy,hd⟩ := (directed_distance L Q).1 x hx
    rw [inf_comm,← (hat_subset Q L).mp (h Q hQ)] at hd
    exact ⟨y,⟨Q,hQ,hy⟩,hd.trans_lt he'⟩
  rintro _ ⟨Q,hQ,hx⟩
  exact h Q hQ hx

theorem closed_iff :
    Named (X : Set (I → Space S)) ↔
      IsClosed (X : Set (I → Space S)) ∧
        ∀ x ∈ X, hat (support x) ⊆ (X : Set (I → Space S)) := by
  constructor
  · rintro ⟨P,hP⟩
    rw [← hP]
    exact ⟨closed P,fun _ hx => support_le (hP.symm.subset hx)⟩
  rintro ⟨h,hx⟩
  have he : unionInside X = (X : Set (I → Space S)) := by
    ext x
    exact ⟨fun ⟨_,hp,hy⟩ => hp hy,fun hy => ⟨_,hx x hy,support_mem x⟩⟩
  have hn := union_closed X
  rwa [he,h.closure_eq] at hn

#print axioms near_sup
#print axioms envelope
#print axioms union_closed
#print axioms closed_iff

end Graviterra.Hat.Entropy
