import TetraStereo.Gaussian.ColumnMinimumTrace
import TetraStereo.Gaussian.ColumnMinimumDiagram
import TetraStereo.Gaussian.ColumnInvariantClassification

/-!
# Graviterra — realize every ordinary coefficient subspace

The realization consists of tuples satisfying the scalar equations
annihilating the given subspace. These equations are old whenever the
coefficient graphs are old. Recovering the coefficient space gives
exactly the original subspace, by elementary linear separation.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Function Set Hat ColumnInvariant ScalarTerms
variable {S : Hat.System} {I E : Type} [Fintype I] [Field E]
  {D : Old (Space S)} {f : E →+* AddMonoid.End (Space S)}

def equations (W : Submodule E (I → E)) : Set (I → E) :=
  {q | ∀ x ∈ W, ∑ i, q i * x i = 0}

def model (f : E →+* AddMonoid.End (Space S)) (W : Submodule E (I → E)) :
    Set (I → Space S) :=
  {v | ∀ q : equations W, ∑ i, f (q.val i) (v i) = 0}

theorem model_stable (f : E →+* AddMonoid.End (Space S)) (W : Submodule E (I → E)) :
    Stable f (model f W) := by
  intro T ht x hx q
  have h := congrArg T (hx q)
  rw [map_sum,T.map_zero] at h
  exact (Finset.sum_congr rfl fun i _ => (ht (q.val i) (x i)).symm).trans h

theorem model_old [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
    (cl : ScalarGenerated.Closed (ambient S) D) (lin : WithLinear D ℚ)
    (graphs : ∀ a, D.has (ScalarTerms.graph (f a))) (W : Submodule E (I → E)) :
    D.has (model f W) := by
  apply (arity hd cl lin I).all
    (fun q : equations W => {v : I → Space S | ∑ i, f (q.val i) (v i) = 0})
  intro q
  exact D.sub (J := I) id (row lin q.val graphs)

theorem model_named [Module ℚ (Space S)] (graphs : ∀ a, (ambient S).alg.has (ScalarTerms.graph (f a)))
    (W : Submodule E (I → E)) : Named (model f W) :=
  model_old (D := (ambient S).alg) (fun h => h) (fun h _ => h) (Hat.linear S) graphs W

theorem separate {W : Submodule E (I → E)} {a : I → E} (ha : a ∉ W) :
    ∃ q : equations W, ∑ i, q.val i * a i ≠ 0 := by
  classical
  obtain ⟨L,ne,h⟩ := Submodule.exists_le_ker_of_notMem ha
  let q : I → E := fun i => L (Pi.single i 1)
  have eq (b : I → E) : ∑ i, q i * b i = L b := by
    have e : ∑ i, b i • (Pi.single i 1 : I → E) = b := by
      funext j
      rw [Finset.sum_apply,Fintype.sum_eq_single j]
      · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      intro i hi
      rw [Pi.smul_apply,Pi.single_eq_of_ne hi.symm,smul_zero]
    calc
      _ = L (∑ i, b i • (Pi.single i 1 : I → E)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (L.map_smul _ _).symm
      _ = L b := congrArg L e
  exact ⟨⟨q,fun b hb => (eq b).trans (h hb)⟩,fun e => ne ((eq a).symm.trans e)⟩

theorem dot (f : E →+* AddMonoid.End (Space S)) (q a : I → E) (v : Space S) :
    ∑ i, f (q i) (f (a i) v) = f (∑ i, q i * a i) v := by
  rw [map_sum,AddMonoidHom.finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; rfl

theorem trace_model (W : Submodule E (I → E)) (hp : Named (model f W)) :
    trace f hp = W := by
  ext a
  constructor
  · intro ha
    by_contra ne
    obtain ⟨q,hq⟩ := separate ne
    letI := space_nontrivial S
    obtain ⟨z,hz⟩ := exists_ne (0 : Space S)
    have h : ∑ i, f (q.val i) (f (a i) z) = 0 := ha z q
    rw [dot] at h
    exact hz (injective_at f hq (h.trans (f _).map_zero.symm))
  intro ha v q
  change ∑ i, f (q.val i) (f (a i) v) = 0
  rw [dot,q.property a ha,map_zero]
  rfl

theorem model_rank (W : Submodule E (I → E)) (hp : Named (model f W)) :
    rank (model f W) = (Module.finrank E W : ℝ) := by
  rw [trace_rank hp (model_stable f W),trace_model]

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.model_old
#print axioms Graviterra.ColumnMinimum.model_named
#print axioms Graviterra.ColumnMinimum.trace_model
#print axioms Graviterra.ColumnMinimum.model_rank
