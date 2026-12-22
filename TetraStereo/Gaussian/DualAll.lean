import TetraStereo.Gaussian.DualSharp
import Mathlib.Data.Real.Archimedean

/-!
# Graviterra — uniform defect in every positive arity

Use the rank metric r(P ⊔ Q) - r(P ⊓ Q). On the good part the transported
duality agrees with the original one. A graph in arity two attains the
resulting bound whenever its operator discrepancy equals the bad mass.
The hypotheses are rank laws for labels, restrictions and graph meets.
-/

noncomputable section
namespace Graviterra.Dual

open ScalarAdjoint

variable {A : Type*} [Ring A] [StarRing A] {R : Ranked A}
  {L : ℕ → Type*} [∀ m, Lattice (L m)]

/-- The second graph orientation is (-Ty,y). The intersection of two such
graphs is parameterized by the kernel of the difference. -/
structure Diagram (R : Ranked A) (L : ℕ → Type*) [∀ m, Lattice (L m)] where
  rk : ∀ m, L m → ℝ
  dual : ∀ m, L m → L m
  act : ∀ m, L m → L m
  rev : A → L 2
  modular : ∀ m (x y : L m), rk m (x ⊔ y) + rk m (x ⊓ y) = rk m x + rk m y
  graph : ∀ a, rk 2 (rev a) = 1
  meet : ∀ a b, rk 2 (rev a ⊓ rev b) = 1 - R.rk (a-b)

namespace Diagram

variable (D : Diagram R L)

def gap (m : ℕ) (x : L m) : ℝ :=
  let p := D.act m (D.dual m x)
  let q := D.dual m (D.act m x)
  D.rk m (p ⊔ q) - D.rk m (p ⊓ q)

def readings : Set ℝ := {d | ∃ (m : ℕ) (_ : 0 < m) (x : L m), d = D.gap m x / m}

/-- Restrictions to the good and bad pieces of the diagram.
Only the good restriction has to preserve the two lattice operations. -/
structure Split (d : ℝ) where
  good : ∀ m, L m → L m
  bad : ∀ m, L m → L m
  decomp : ∀ m (x : L m), D.rk m x = D.rk m (good m x) + D.rk m (bad m x)
  join : ∀ m (x y : L m), good m (x ⊔ y) = good m x ⊔ good m y
  meet : ∀ m (x y : L m), good m (x ⊓ y) = good m x ⊓ good m y
  bound : ∀ m (x : L m), 0 ≤ D.rk m (bad m x) ∧ D.rk m (bad m x) ≤ m*d
  respect : ∀ m (x : L m), good m (D.act m (D.dual m x)) =
    good m (D.dual m (D.act m x))

theorem upper {d : ℝ} (S : D.Split d) : d ∈ upperBounds D.readings := by
  rintro _ ⟨m,hm,x,rfl⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
  let p := D.act m (D.dual m x)
  let q := D.dual m (D.act m x)
  have h : S.good m p = S.good m q := S.respect m x
  change D.rk m (p ⊔ q) - D.rk m (p ⊓ q) ≤ _
  rw [S.decomp m (p ⊔ q), S.decomp m (p ⊓ q), S.join, S.meet, h, sup_idem, inf_idem,
    mul_comm d]
  linarith only [(S.bound m (p ⊔ q)).2, (S.bound m (p ⊓ q)).1]

/-- Graph rules carry the adjoint graph to a reversed graph and give
the reversed graph of the adjoint on the image. -/
def Witness (a b : A) : Prop :=
  ∃ x : L 2, D.act 2 (D.dual 2 x) = D.rev a ∧ D.dual 2 (D.act 2 x) = D.rev b

theorem observed {a b : A} (w : D.Witness a b) : R.rk (b-a) ∈ D.readings := by
  obtain ⟨x,hx,hy⟩ := w
  refine ⟨2, by decide, x, ?_⟩
  have h := D.modular 2 (D.rev b) (D.rev a)
  rw [D.graph, D.graph, D.meet] at h
  simp only [gap, hx, hy, sup_comm (D.rev a), inf_comm (D.rev a), D.meet, Nat.cast_ofNat]
  linarith only [h]

theorem greatest {a b : A} {d : ℝ} (S : D.Split d) (w : D.Witness a b)
    (sat : R.rk (b-a) = d) :
    IsGreatest D.readings d ∧ sSup D.readings = d := by
  have h : IsGreatest D.readings d := ⟨sat ▸ D.observed w, D.upper S⟩
  exact ⟨h, h.csSup_eq⟩

end Diagram

open scoped IntermediateField
variable {B F : Type*} [Field B] [Field F] [Algebra B F] {f : F →+* A} {q : A}

/-- Every ε on the lower boundary, simultaneously for all functions.
The split is required on the complement of q and its adjoint, and
only the marked generator graph is needed to attain the supremum. -/
theorem uniform (P : Pieces f q) (N : Normal R)
    (σ : F ≃ₐ[B] F) (t : F) (ht : σ t = t⁻¹) (hm : t ≠ t⁻¹)
    (D : Diagram R L) (S : D.Split (R.rk (1-(q+star q))))
    (w : D.Witness (P.mixed σ (σ t)) (star (P.mixed σ t))) :
    IsGreatest D.readings (1-2*R.rk q) ∧
    sSup D.readings = 1-2*R.rk q ∧
    ∀ x ∈ B⟮t⟯, x ∉ B⟮t+t⁻¹⟯ →
      R.rk (P.mixed σ x - f x) = (1 - sSup D.readings)/2 := by
  have ht' : σ (σ t) = t := by rw [ht, map_inv₀, ht, inv_inv]
  have he := (P.moved N σ ht' (by rw [ht]; exact hm.symm)).2
  rw [P.bad_mass N] at S
  obtain ⟨hg,hs⟩ := D.greatest S w he
  refine ⟨hg,hs,?_⟩
  intro x hx hn
  have h := (P.moved N σ (inversion_twice σ t ht hx)
    (mt (fixed_iff σ t ht hm hx).mp hn)).1
  linarith only [h,hs]

/-- Every competing graph is included in the all-arity comparison. -/
theorem uniform_lower (N : Normal R) (D : Diagram R L) {ε : ℝ}
    (h : ε ∈ upperBounds D.readings) (g : F →+* A) {x y : F} (hne : x ≠ y)
    (w : D.Witness (g y) (star (g x))) (c : A) (hc : star c = c) :
    (1-ε)/2 ≤ R.rk (g x - c) := by
  have hb := bound R (g x) (g y) c hc
  rw [N.separated g hne] at hb
  linarith only [hb,h (D.observed w)]

#print axioms Diagram.upper
#print axioms Diagram.observed
#print axioms Diagram.greatest
#print axioms uniform
#print axioms uniform_lower

end Graviterra.Dual
end
