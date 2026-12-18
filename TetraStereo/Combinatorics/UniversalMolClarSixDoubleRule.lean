import TetraStereo.Combinatorics.UniversalMolClarSixDoubleNormalize

/-! # Real sections with independently optional tangents at zero and infinity
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {n : ℕ} {S : Finset ℂ} {l h : Bool} {x y : ℂ}

def Rule (n : ℕ) (l h : Bool) (S : Finset ℂ) :=
  ∀ P Q : ℂ[X], P.natDegree ≤ n → Q.natDegree ≤ n → Reflect P → Reflect Q →
    Free P Q → (l = true → minor P Q 0 1 = 0) →
    (h = true → minor P Q n (n-1) = 0) → ¬Silent P Q S

def Safe (n : ℕ) (l h : Bool) (S : Finset ℂ) (x y : ℂ) :=
  ¬∃ r : Boxed n × Boxed n, Silent (body r.1) (body r.2) S ∧
    (l = true → divided r.1 r.2 x = 0) ∧
    (h = true → divided (flip r.1) (flip r.2) y = 0) ∧
    ∃ i j : Fin (n+1), Pins (body r.1) (body r.2) i j

theorem Safe.test (a : Safe n l h S x y)
    {P Q : ℂ[X]} (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n)
    (r : Reflect P) (t : Reflect Q) (g : Free P Q)
    (b : l = true → (x = 0 ∧ minor P Q 0 1 = 0) ∨
      (0 < x.im ∧ secant P Q x (conj x) = 0))
    (d : h = true → (y = 0 ∧ minor P Q n (n-1) = 0) ∨
      (∃ z : ℂ, y = z⁻¹ ∧ 0 < z.im ∧ secant P Q z (conj z) = 0))
    (s : Silent P Q S) : False := by
  obtain ⟨u,v,m,w,e⟩ := boxed_all g p q r t
  refine a ⟨(u,v),fun z i => e z (s z i),?_,?_,m⟩
  · intro i
    change divided u v x = 0
    rcases b i with ⟨rfl,j⟩|⟨f,j⟩
    · rw [divided_origin]
      exact w _ _ j
    have z := e _ j
    rw [←divided_mul] at z
    exact (mul_eq_zero.mp z).resolve_left
      (sub_ne_zero.mpr (Complex.conj_eq_iff_im.not.mpr f.ne'))
  intro i
  change divided (flip u) (flip v) y = 0
  rcases d i with ⟨rfl,j⟩|⟨z,rfl,f,j⟩
  · rw [flip_origin]
    exact w _ _ j
  exact flip_secant _ _ f (e _ j)

theorem safe_iff : Safe n l h S 0 0 ↔ Rule n l h S := by
  constructor
  · intro a P Q p q r t f b d s
    exact a.test p q r t f (fun i => Or.inl ⟨rfl,b i⟩) (fun i => Or.inl ⟨rfl,d i⟩) s
  rintro g ⟨⟨u,v⟩,s,a,b,i,j,p⟩
  exact g _ _ (body_degree u) (body_degree v) (body_real _) (body_real _) p.free
    (fun m => (divided_origin _ _).symm.trans (a m))
    (fun m => (flip_origin _ _).symm.trans (b m)) s

theorem ordinary : Rule n false false S ↔ RealSection n S := by
  exact ⟨fun g P Q p q r t f => g P Q p q r t f (by simp) (by simp),
    fun g P Q p q r t f _ _ => g P Q p q r t f⟩

assert_kernel_only Safe.test
assert_kernel_only safe_iff
end
end TetraStereo.Clar.Six.Double
