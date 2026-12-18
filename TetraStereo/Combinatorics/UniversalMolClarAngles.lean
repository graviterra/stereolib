import TetraStereo.Combinatorics.UniversalMolClarTree

/-! # Two choices per phase comparison

The edge product is determined up to conjugation. Holding one
nonzero coefficient fixed makes the edge choices an injective code
for every vector with the same single-site and pair intensities.
-/
namespace TetraStereo.Clar.Comparison
open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

theorem edge_choice {a b c d : ℂ} (x : Complex.normSq a = Complex.normSq c) (y : Complex.normSq b = Complex.normSq d)
    (s : Complex.normSq (a+b) = Complex.normSq (c+d)) :
    c * conj d = a * conj b ∨ c * conj d = conj (a * conj b) := by
  rw [normSq_add,normSq_add,x,y] at s
  have re : (c * conj d).re = (a * conj b).re := by linarith
  have eq : Complex.normSq (c * conj d) = Complex.normSq (a * conj b) := by simp [x,y]
  rw [normSq_apply,normSq_apply,re] at eq
  have im : (c * conj d).im ^ 2 = (a * conj b).im ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp im with f|f
  · exact .inl (Complex.ext re f)
  · exact .inr (Complex.ext re f)

variable {D : Type*} {a b : D → ℂ} {T : Finset (D × D)} {r : D}

def Full (a : D → ℂ) := ∀ i, a i ≠ 0

def Data (T : Finset (D × D)) (a b : D → ℂ) :=
  (∀ i, Complex.normSq (a i) = Complex.normSq (b i)) ∧
  (∀ e ∈ T, Complex.normSq (a e.1 + a e.2) = Complex.normSq (b e.1 + b e.2))

theorem Data.full (h : Data T a b) (f : Full a) : Full b := by
  intro i n
  exact f i (normSq_eq_zero.mp ((h.1 i).trans (normSq_eq_zero.mpr n)))

def choices (T : Finset (D × D)) (r : D) (a : D → ℂ) :=
  { b | Data T a b ∧ b r = a r }

def signature (a b : D → ℂ) (e : D × D) :=
  decide (b e.1 * conj (b e.2) = a e.1 * conj (a e.2))

theorem determined {c : D → ℂ} (h : Data T a b) (k : Data T a c)
    (e : D × D) (he : e ∈ T) (g : signature a b e = signature a c e) :
    b e.1 * conj (b e.2) = c e.1 * conj (c e.2) := by
  have s := edge_choice (h.1 _) (h.1 _) (h.2 e he)
  have t := edge_choice (k.1 _) (k.1 _) (k.2 e he)
  simp only [signature,decide_eq_decide] at g
  by_cases f : b e.1 * conj (b e.2) = a e.1 * conj (a e.2)
  · exact f.trans (g.mp f).symm
  exact (s.resolve_left f).trans (t.resolve_left (mt g.mpr f)).symm

variable [Fintype D]

theorem encode_inj (t : Reaches T r univ) (f : Full a) :
    Function.Injective (fun b : choices T r a => fun e : T => signature a b.val e.val) := by
  intro b c g
  apply Subtype.ext
  funext i
  refine t (fun j => b.val j = c.val j) (b.property.2.trans c.property.2.symm) ?_ i (mem_univ i)
  intro e he eq
  have d := determined b.property.1 c.property.1 e he (congrFun g ⟨e,he⟩)
  rw [← eq] at d
  exact (starRingEnd ℂ).injective (mul_left_cancel₀ (b.property.1.full f _) d)

theorem count (t : Reaches T r univ) (f : Full a) :
    ∃ S : Finset (D → ℂ), (S : Set (D → ℂ)) = choices T r a ∧ S.card ≤ 2 ^ T.card := by
  letI := Fintype.ofInjective _ (encode_inj t f)
  refine ⟨(choices T r a).toFinset,Set.coe_toFinset _,?_⟩
  simpa using Fintype.card_le_of_injective _ (encode_inj t f)

assert_kernel_only edge_choice
assert_kernel_only count
end
end TetraStereo.Clar.Comparison
