import TetraStereo.Gaussian.ColumnInvariantRank

/-!
# Graviterra — repetition of arbitrary finite labels

The degree copies live in the product index type. Projecting off one
copy has image the previous product and kernel a copy of the original
label. This proves the normalization for old parameters in all arities.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function ScalarTerms ScalarTable ColumnInvariant
variable {V I J : Type} [AddCommGroup V] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (J → V)} [Fintype J]

def copies (I : Type) (P : Set (J → V)) : Set (I × J → V) :=
  {x | ∀ i, x ∘ ColumnInvariant.block i ∈ P}

theorem copies_old [Fintype I] (hp : D.has P) : D.has (copies I P) :=
  D.all _ fun i => D.pull (ColumnInvariant.block i) hp

def rest : I × J → Option I × J := fun p => (some p.1,p.2)
def front : J → Option I × J := fun j => (none,j)

def split (u : I × J → V) (v : J → V) : Option I × J → V
  | (some i,j) => u (i,j)
  | (none,j) => v j

theorem copies_step (hp : H.alg.has P) :
    select rest '' copies (Option I) P = copies I P ∧
    select front '' part (select rest) (copies (Option I) P) = P := by
  constructor
  · ext u
    constructor
    · rintro ⟨x,hx,rfl⟩ i
      exact hx (some i)
    intro h
    refine ⟨split u 0,?_,rfl⟩
    rintro (_|i)
    · exact H.zero hp
    exact h i
  ext v
  constructor
  · rintro ⟨_,h,rfl⟩
    exact h.1 none
  intro h
  refine ⟨split 0 v,⟨?_,rfl⟩,rfl⟩
  rintro (_|i)
  · exact h
  exact H.zero hp

theorem copies_rank (T : Ranks H) (hp : H.alg.has P) (I : Type) [Fintype I] :
    S.G.d (copies I P) = (Fintype.card I : ℝ) * S.G.d P := by
  refine Fintype.induction_empty_option (P := fun I [_] =>
    S.G.d (copies I P) = (Fintype.card I : ℝ) * S.G.d P) ?_ ?_ ?_ I
  · intro A B _ e ih
    letI := Fintype.ofEquiv B e.symm
    let r : B × J ≃ A × J := e.symm.prodCongr (Equiv.refl J)
    have he : {x : A × J → V | x ∘ r ∈ copies B P} = copies A P := by
      ext x
      constructor
      · intro h i
        have t : x ∘ ColumnInvariant.block (e.symm (e i)) ∈ P := h (e i)
        rwa [e.symm_apply_apply] at t
      exact fun h i => h (e.symm i)
    rw [reindex_rank T (copies_old hp) r,he,← Fintype.card_congr e]
    exact ih
  · have eq : copies PEmpty P = {0} := by
      ext v
      exact iff_of_true (fun i => i.elim) (funext fun p => p.1.elim)
    change S.G.d (copies PEmpty P) = (Fintype.card PEmpty.{1} : ℝ) * S.G.d P
    rw [eq,T.empty]
    simp
  intro A _ ih
  have h := copies_old (I := Option A) hp
  obtain ⟨hi,hk⟩ := copies_step (I := A) hp
  have d := select_rank T (kernel_old h rest) front (by
    intro x hx hz
    funext p
    rcases p with ⟨_|i,j⟩
    · exact congrFun hz j
    exact congrFun hx.2 (i,j))
  rw [nullity T (select_has H.alg rest) h,d,hi,hk,ih,Fintype.card_option,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul]

#print axioms copies_old
#print axioms copies_step
#print axioms copies_rank

end Graviterra.ColumnCompanion
end
