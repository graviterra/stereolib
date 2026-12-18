import TetraStereo.Combinatorics.UniversalMolClarTorusPure

/-! # A global parametrization with one phase fixed

For an arbitrary nonvanishing coefficient vector the relative phases
identify the pure density matrices bijectively.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density)
variable {h : ℕ} {w c : Label h → ℂ}

def phased (w : Label h → ℂ) (u : Parameters h) (s : Label h) : ℂ :=
  if e : s = origin h then w s else (u ⟨s,e⟩).val * w s

@[simp] theorem phased_origin (w : Label h → ℂ) (u : Parameters h) :
    phased w u (origin h) = w (origin h) := dif_pos rfl

theorem phased_free (w : Label h → ℂ) (u : Parameters h) (s : Free h) :
    phased w u s.val = (u s).val * w s.val := dif_neg s.property

theorem phased_moduli (w : Label h → ℂ) (u : Parameters h) : sameModuli w (phased w u) := by
  intro s
  unfold phased
  split
  · rfl
  next e => rw [map_mul,(u ⟨s,e⟩).property,one_mul]

theorem phased_injective (n : ∀ s, w s ≠ 0) : Function.Injective (phased w) := by
  intro a b e
  funext s
  apply Subtype.ext
  exact mul_right_cancel₀ (n s.val)
    ((phased_free w a s).symm.trans ((congrFun e s.val).trans (phased_free w b s)))

theorem sameModuli.nonzero (e : sameModuli w c) (n : ∀ s, w s ≠ 0) (s : Label h) :
    c s ≠ 0 := by
  intro k
  exact n s (Complex.normSq_eq_zero.mp ((e s).symm.trans (Complex.normSq_eq_zero.mpr k)))

theorem sameModuli.ratio (e : sameModuli w c) (n : ∀ s, w s ≠ 0) (s : Label h) :
    Complex.normSq (c s / w s) = 1 := by
  rw [map_div₀,e s,div_self (mt Complex.normSq_eq_zero.mp (n s))]

theorem repin (n : ∀ s, w s ≠ 0) (e : sameModuli w c) :
    ∃ u : Parameters h, density (vector (phased w u)) = density (vector c) := by
  let a := w (origin h) / c (origin h)
  have au : Complex.normSq a = 1 := by
    unfold a
    rw [map_div₀,e _,div_self (mt Complex.normSq_eq_zero.mp (n _))]
  let u : Parameters h := fun s => ⟨a * (c s.val / w s.val),by
    rw [map_mul,au,e.ratio n,one_mul]⟩
  have m : phased w u = a • c := by
    funext s
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases k : s = origin h
    · subst s
      rw [phased_origin]
      exact (div_mul_cancel₀ _ (e.nonzero n _)).symm
    rw [phased,dif_neg k]
    change a * (c s / w s) * w s = _
    rw [mul_assoc,div_mul_cancel₀ _ (n s)]
  exact ⟨u,by rw [m,ray_phase c au]⟩

def parametrize (w : Label h → ℂ) (u : Parameters h) : pureSet w :=
  ⟨density (vector (superpose (phased w u))),
    pure_iff.mpr ⟨_,phased_moduli w u,prepared_density _⟩⟩

theorem parametrize_injective (n : ∀ s, w s ≠ 0) : Function.Injective (parametrize w) := by
  intro a b e
  have p : density (vector (superpose (phased w a))) =
      density (vector (superpose (phased w b))) := congrArg Subtype.val e
  rw [prepared_density,prepared_density] at p
  exact phased_injective n (pinned_eq (n _) (phased_origin w a)
    (phased_origin w b) (embed_injective _ p))

theorem parametrize_surjective (n : ∀ s, w s ≠ 0) : Function.Surjective (parametrize w) := by
  rintro ⟨M,m⟩
  obtain ⟨c,e,rfl⟩ := pure_iff.mp m
  obtain ⟨u,t⟩ := repin n e
  exact ⟨u,Subtype.ext ((prepared_density _).trans (congrArg (embed h) t))⟩

def phaseEquiv (n : ∀ s, w s ≠ 0) : Parameters h ≃ pureSet w :=
  Equiv.ofBijective (parametrize w) ⟨parametrize_injective n,parametrize_surjective n⟩

assert_kernel_only phased_moduli
assert_kernel_only repin
assert_kernel_only parametrize_injective
assert_kernel_only parametrize_surjective
assert_kernel_only phaseEquiv
end
end TetraStereo.Clar.Torus
