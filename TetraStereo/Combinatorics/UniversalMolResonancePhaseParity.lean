import TetraStereo.Combinatorics.UniversalMolResonancePhaseOrthogonal

/-!
# Two singlets with opposite permutation characters

Exchange the triangles or simultaneously exchange the two base sites
within each triangle. The cubic singlet and the scalar singlet have
opposite signs for both permutations. The quartic triplet is even
under both. These tests apply to all linear combinations in each block.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Parity
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def flip (s : Config) : Config := ![s 0,s 2,s 1,s 3,s 5,s 4]
def exchange (s : Config) : Config := ![s 3,s 4,s 5,s 0,s 1,s 2]

def expand (b : Block) (m : Magnetic b) (c : Fin (dim b) → ℝ) (s : Config) :=
  ∑ j, c j * vec ⟨⟨b,m⟩,j⟩ s

private theorem liftSign (b : Block) (m : Magnetic b) (c : Fin (dim b) → ℝ)
    (perm : Config → Config) (k : ℤ)
    (check : ∀ (m : Magnetic b) (j : Fin (dim b)) s,
      col ⟨⟨b,m⟩,j⟩ (perm s) = k * col ⟨⟨b,m⟩,j⟩ s) (s : Config) :
    expand b m c (perm s) = k * expand b m c s := by
  unfold expand vec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [check,Int.cast_mul]
  ring

theorem scalar (m : Magnetic 0) (c : Fin (dim 0) → ℝ) (s : Config) :
    expand 0 m c (flip s) = -expand 0 m c s ∧
    expand 0 m c (exchange s) = expand 0 m c s := by
  constructor
  · simpa using liftSign 0 m c flip (-1) (by decide +kernel) s
  · simpa using liftSign 0 m c exchange (1) (by decide +kernel) s

theorem cubic (m : Magnetic 2) (c : Fin (dim 2) → ℝ) (s : Config) :
    expand 2 m c (flip s) = expand 2 m c s ∧
    expand 2 m c (exchange s) = -expand 2 m c s := by
  constructor
  · simpa using liftSign 2 m c flip (1) (by decide +kernel) s
  · simpa using liftSign 2 m c exchange (-1) (by decide +kernel) s

theorem quartic (m : Magnetic 7) (c : Fin (dim 7) → ℝ) (s : Config) :
    expand 7 m c (flip s) = expand 7 m c s ∧
    expand 7 m c (exchange s) = expand 7 m c s := by
  constructor
  · simpa using liftSign 7 m c flip (1) (by decide +kernel) s
  · simpa using liftSign 7 m c exchange (1) (by decide +kernel) s

/-- A real perturbation preserving either exchange has zero matrix element
between these two singlet blocks. Only the stated symmetry is used. -/
theorem selection (p : Config → Config) (inv : Function.Involutive p)
    (u v : Config → ℝ) (odd : ∀ s, u (p s) = -u s) (even : ∀ s, v (p s) = v s)
    (L : (Config → ℝ) →ₗ[ℝ] (Config → ℝ))
    (symm : ∀ w s, L w (p s) = L (w ∘ p) s) :
    (∑ s, u s * L v s) = 0 := by
  have ev : v ∘ p = v := funext even
  have e : (∑ s, u (p s) * L v (p s)) = ∑ s, u s * L v s :=
    Equiv.sum_comp (Equiv.ofBijective p inv.bijective) (fun s => u s * L v s)
  simp only [odd,symm,ev,neg_mul,Finset.sum_neg_distrib] at e
  linarith

theorem involutions : Function.Involutive flip ∧ Function.Involutive exchange := by
  unfold Function.Involutive
  decide +kernel

assert_kernel_only scalar
assert_kernel_only cubic
assert_kernel_only quartic
assert_kernel_only selection
assert_kernel_only involutions
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Parity
