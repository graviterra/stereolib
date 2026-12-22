import TetraStereo.Gaussian.HatGeometry
import TetraStereo.Gaussian.HatOperations
import TetraStereo.Gaussian.HatField
import TetraStereo.Gaussian.ScalarTable

/-!
# Graviterra — the original arithmetic table as a complete ranked ambient model

Every named predicate is a literal hat. No disintegration, chosen coordinates
in a rank completion, or comparison with a different model is needed.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Cardinal ScalarWitness ScalarTerms
open scoped Cardinal

variable (S : System)

def table : Old (Space S) where
  has := Named
  full := ⟨_,hat_top S _⟩
  cap := named_cap
  sub := named_sub
  drop h := named_drop h
  diag := named_diag S

def ambient : Ambient (ranked S) where
  alg := table S
  label h := h
  zero := by
    rintro _ _ _ ⟨P,rfl⟩
    exact hat_zero _
  diff := by
    rintro _ _ _ ⟨P,rfl⟩
    exact fun hx hy => hat_sub P hx hy

theorem ranks : ScalarTable.Ranks (ambient S) where
  add := named_add S
  empty := by
    intro I _
    change rank ({0} : Set (I → Space S)) = _
    rw [← hat_bot,rank_hat,dim_bot]
  whole := by
    intro I _
    change rank (univ : Set (I → Space S)) = _
    rw [← hat_top,rank_hat,dim_top]
  strict := by
    rintro I _ _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩ h he
    change rank (hat P) < rank (hat Q)
    rw [rank_hat,rank_hat]
    exact dim_strict h he
  one := by
    rintro _ ⟨P,rfl⟩
    exact (rank_hat P).trans (weight_un P).symm
  flip := flip_rank

theorem linear [Module ℚ (Space S)] : WithLinear (table S) ℚ where
  scalar := named_rat S
  sum := named_add S

theorem rational_linear (h : CharZeroDefect S) :
    letI := rational S h
    WithLinear (table S) ℚ := by
  letI := rational S h
  exact linear S

theorem has_graph (T : Operators S) : (ambient S).alg.has (graph (liftEnd S T)) :=
  named_graph S T

theorem has_scalar (a : ℕ → ℤ) : (ambient S).alg.has (graph (scalarSeq S a)) :=
  scalarSeq_graph S a

theorem central (a : ℕ → ℤ) {T : Space S → Space S}
    (h : (ambient S).alg.has (graph T)) (x : Space S) :
    scalarSeq S a (T x) = T (scalarSeq S a x) :=
  scalarSeq_commute S a h x

theorem preserve (a : ℕ → ℤ) {I : Type} {P : Set (I → Space S)}
    (h : (ambient S).alg.has P) (u : I → Space S) (hu : u ∈ P) :
    scalarSeq S a ∘ u ∈ P := scalarSeq_preserve S a h u hu

theorem space_sum : #(Space S ⊕ Space S) ≤ 𝔠 := by
  rw [mk_sum,card_space,lift_id,continuum_add_self]

#print axioms table
#print axioms ambient
#print axioms ranks
#print axioms linear
#print axioms rational_linear
#print axioms has_graph
#print axioms central
#print axioms preserve
#print axioms space_sum

end Graviterra.Hat
