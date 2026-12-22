import TetraStereo.Gaussian.ColumnMinimumIntegral
import TetraStereo.Gaussian.ScalarFullRank

/-!
# Graviterra — one finite witness for scalar membership on a simple piece

For a single arithmetic scalar preserving the generators, distance to
the completed old diagram is either zero or one. The strict contact
test already has a witness in the original finite fragment whenever
the scalar is old. No stopping bound on the search for such a witness
is asserted.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Hat ScalarTerms ColumnInvariant
variable {S : Hat.System} {E : Type} [Field E] {D : Old (Space S)}
  {f : E →+* AddMonoid.End (Space S)} {B : Subfield E} {c : E}

theorem scalar_stable (f : E →+* AddMonoid.End (Space S)) (c : E) :
    Stable f (ScalarTerms.graph (f c)) :=
  fun T ht x hx => (ht c (x false)).symm.trans (congrArg T hx)

theorem scalar_invariant (h : ScalarTable.Preserves D (f c)) :
    Invariant D (ScalarTerms.graph (f c)) :=
  fun T ht x hx => (commute h ht (x false)).symm.trans (congrArg T hx)

theorem scalar_mem (cen : Center D f B) (keep : ScalarTable.Preserves D (f c))
    (hc : D.has (ScalarTerms.graph (f c))) : c ∈ B := by
  obtain ⟨a,e⟩ := cen _ hc (fun U h x => (commute keep h x).symm)
  letI := space_nontrivial S
  obtain ⟨z,hz⟩ := exists_ne (0 : Space S)
  by_contra no
  have h : c-a.val ≠ 0 := sub_ne_zero.mpr (fun q => no (q.symm ▸ a.property))
  have eq : f (c-a.val) z = 0 := by rw [map_sub,e,sub_self]; rfl
  exact hz (injective_at f h (eq.trans (f _).map_zero.symm))

theorem outside [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
    (cl : ScalarGenerated.Closed (ambient S) D) (lin : WithLinear D ℚ)
    (hs : Simple D) (cen : Center D f B)
    (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
    (keep : ScalarTable.Preserves D (f c)) (no : c ∉ B) :
    (∀ P, D.has P → 1 ≤ gap P (ScalarTerms.graph (f c))) ∧
    (∃ P, D.has P ∧ gap P (ScalarTerms.graph (f c)) = 1) := by
  constructor
  · intro P hp
    by_contra! d
    exact no (scalar_mem cen keep ((unit_threshold hd cl lin hs cen hc (scalar_stable f c)
      (scalar_invariant keep)).mpr ⟨P,hp,d⟩))
  have r : rank (ScalarTerms.graph (f c)) = 1 := ScalarTable.graph_rank (ranks S) hc
  have z : rank ({0} : Set (Bool → Space S)) = 0 := (ranks S).empty
  refine ⟨{0},ScalarTable.bot_has D,?_⟩
  rw [gap,inter_eq_self_of_subset_left (singleton_subset_iff.mpr (zero hc)),z,r]
  norm_num

variable [Module ℚ (Space S)] {L : ScalarSyntax.ListOf (Space S)}
  (A : ScalarGenerated.Source (ambient S) L)
  (hs : Simple (ScalarGenerated.complete A))
  (cen : Center (ScalarGenerated.complete A) f B)
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : ∀ i, ∀ x ∈ L.pred i, f c ∘ x ∈ L.pred i)

include hs cen hc keep

theorem finite_witness :
    (ScalarGenerated.complete A).has (ScalarTerms.graph (f c)) ↔
      ∃ P, (ScalarGenerated.fragment L).has P ∧
        rank P < 2 * rank (P ∩ ScalarTerms.graph (f c)) := by
  have r : rank (ScalarTerms.graph (f c)) = 1 := ScalarTable.graph_rank (ranks S) hc
  constructor
  · intro h
    obtain ⟨P,hp,d⟩ := h.2 1 zero_lt_one
    change gap (ScalarTerms.graph (f c)) P < 1 at d
    rw [gap,r,inter_comm] at d
    exact ⟨P,hp,by linarith only [d]⟩
  rintro ⟨P,hp,d⟩
  have inv : ScalarTable.Preserves (ScalarGenerated.complete A) (f c) :=
    fun {_} [_] {_} hp => ScalarGenerated.keeps A hc keep hp
  apply (unit_threshold (ScalarGenerated.incl A) (fun h a => ScalarGenerated.closed A h a)
    (ScalarGenerated.lin A) hs cen hc (scalar_stable f c) (scalar_invariant inv)).mpr
  refine ⟨P,ScalarClosed.into _ _ hp,?_⟩
  rw [gap,r]
  linarith only [d]

theorem field_witness (named : ∀ a : B,
    (ScalarGenerated.complete A).has (ScalarTerms.graph (f a.val))) :
    c ∈ B ↔ ∃ P, (ScalarGenerated.fragment L).has P ∧
      rank P < 2 * rank (P ∩ ScalarTerms.graph (f c)) := by
  rw [← finite_witness A hs cen hc keep]
  exact ⟨fun h => named ⟨c,h⟩,scalar_mem cen (ScalarGenerated.keeps A hc keep)⟩

theorem field_level_witness (named : ∀ a : B,
    (ScalarGenerated.complete A).has (ScalarTerms.graph (f a.val))) :
    c ∈ B ↔ ∃ n : ℕ, ∃ P ∈ ScalarSyntax.levels (ScalarGenerated.expanded L) n Bool,
      rank P < 2 * rank (P ∩ ScalarTerms.graph (f c)) := by
  rw [field_witness A hs cen hc keep named]
  constructor
  · rintro ⟨P,hp,d⟩
    change P ∈ ScalarSyntax.finite (ScalarGenerated.expanded L) Bool at hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    exact ⟨n,P,hn,d⟩
  rintro ⟨n,P,hp,d⟩
  exact ⟨P,mem_iUnion.mpr ⟨n,hp⟩,d⟩

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.scalar_mem
#print axioms Graviterra.ColumnMinimum.outside
#print axioms Graviterra.ColumnMinimum.finite_witness
#print axioms Graviterra.ColumnMinimum.field_witness
#print axioms Graviterra.ColumnMinimum.field_level_witness
