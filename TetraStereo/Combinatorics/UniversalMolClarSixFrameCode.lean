import TetraStereo.Combinatorics.UniversalMolClarSixFrameReadout

/-! # A product frame of size 4n−5 off the power-of-two obstruction
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {m : ℕ} {S : Finset ℂ}

theorem Strong.univariate (w : Strong m S) {f g : ℂ → ℂ} (p : Low f (m+1)) (q : Low g (m+1))
    (a : ∀ j : Fin (2*m+1), Complex.normSq (f (base j)) = Complex.normSq (g (base j)))
    (b : ∀ z ∈ S, Complex.normSq (f z) = Complex.normSq (g z)) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ z, f z = c * g z := by
  obtain ⟨P,u,t⟩ := p
  obtain ⟨Q,v,y⟩ := q
  have r {U : ℂ[X]} (l : U.natDegree < m+1) : (axis U).natDegree < 2*m+1 := by
    refine natDegree_mul_le.trans_lt ?_
    have h := mate_degree U
    omega
  have e : axis P = axis Q :=
    interpolate (point_inj _) (fun j => by
      rw [axis_real,axis_real,t,y]
      exact congrArg Complex.ofReal (a j)) (r u) (r v)
  obtain ⟨c,h,d⟩ := w.recover (Nat.le_of_lt_succ u) (Nat.le_of_lt_succ v) e
    (fun z k => by rw [t,y];exact b z k)
  exact ⟨c,h,fun z => by rw [←t,←y,d,eval_mul,eval_C]⟩

variable {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℂ V]
  {R : J → Dial} {F : V →ₗ[ℂ] Vector J}

def Identifies (R : J → Dial) (F : V →ₗ[ℂ] Vector J) (m : ℕ) (S : Finset ℂ) : Prop :=
  ∀ x y,
    (∀ j : Fin (2*m+1), probability R (base j) (F x) = probability R (base j) (F y)) →
    (∀ z ∈ S, probability R z (F x) = probability R z (F y)) →
      ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y

theorem Strong.identifies (w : Strong m S)
    (h : Reads R ((response J).comp F)) (d : cost univ.toList R < m+1) :
    Identifies R F m S := by
  intro x y a b
  obtain ⟨c,e,k⟩ := w.univariate
    (low univ.nodup_toList (response_multi (F x)) d)
    (low univ.nodup_toList (response_multi (F y)) d)
    (fun j => probability_eq R (base_neg _) (a j))
    (fun z u => nonreal_prob R (w.above _ u) (b z u))
  refine ⟨c,e,h.detect ?_⟩
  intro z
  rw [map_smul,Pi.smul_apply]
  exact k z

variable [FiniteDimensional ℂ V]

theorem product_retrieval (i : Function.Injective F) (q : Module.finrank ℂ V = m+1)
    (u : 0 < m) (v : ∀ d : ℕ, m ≠ 2^d) :
    ∃ R : J → Dial, ∃ S : Finset ℂ,
      cost univ.toList R = m ∧ Strong m S ∧ Identifies R F m S := by
  obtain ⟨S,h⟩ := strong u v
  obtain ⟨R,l,w,_⟩ := segre_exact (A := (response J).comp F) univ.nodup_toList
    (fun x => response_multi (F x)) ((response_inj J).comp i) q (Nat.succ_pos _)
  exact ⟨R,S,by omega,h,h.identifies w (by omega)⟩

theorem subspace (U : Submodule ℂ (Vector J)) (q : Module.finrank ℂ U = m+1)
    (u : 0 < m) (v : ∀ d : ℕ, m ≠ 2^d) :
    ∃ R : J → Dial, ∃ S : Finset ℂ,
      cost univ.toList R = m ∧ S.card = 2*m-2 ∧ Above S ∧ Identifies R U.subtype m S := by
  obtain ⟨R,S,e,h,t⟩ := product_retrieval U.subtype_injective q u v
  exact ⟨R,S,e,h.size,h.above,t⟩

theorem count (u : 0 < m) : (2*m+1) + (2*m-2) = 4*(m+1)-5 := by omega

assert_kernel_only product_retrieval
assert_kernel_only subspace
assert_kernel_only count
end
end TetraStereo.Clar.Six.Frame
