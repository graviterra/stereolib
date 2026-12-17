import TetraStereo.Combinatorics.UniversalMolResonanceBenzene

/-!
# The entire ambiguity in the six opposite-sublattice pairings

Each singleton left and right spin identifies one rotation and one
reflection. The nine such readings give every cross-sum. This forces
a common shift on the rotations and the opposite shift on reflections.
The proof works in the specified oriented, fixed-site spin basis.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzene
open Equiv Signed Finset
noncomputable section

abbrev Coeff := Fin 3 → ℝ

def total (a b : Coeff) : VectorSpace :=
  (∑ i, a i • v (rotations i)) + ∑ i, b i • v (reflections i)

def oneBit (i : Site) : Bits := fun j => decide (j = i)

set_option maxHeartbeats 1500000 in
theorem private_pair : ∀ i j : Fin 3, ∃ l r : Fin 3,
    (∀ k, oneBit r = oneBit l ∘ rotations k ↔ k = i) ∧
    (∀ k, oneBit r = oneBit l ∘ reflections k ↔ k = j) := by
  decide +kernel

theorem cross_sum (a b : Coeff) (i j l r : Site)
    (he : ∀ k, oneBit r = oneBit l ∘ rotations k ↔ k = i)
    (ho : ∀ k, oneBit r = oneBit l ∘ reflections k ↔ k = j) :
    total a b (oneBit l) (oneBit r) = -(a i + b j) := by
  have card : (univ.filter fun k => oneBit l k).card = 1 := by
    exact (show ∀ q : Site, (univ.filter fun k => oneBit q k).card = 1 by decide +kernel) l
  simp only [total,Pi.add_apply,sum_apply,Pi.smul_apply,smul_eq_mul,v,amp,he,ho,card]
  simp [mul_ite,add_comm]

theorem shift (a b : Coeff) (d : ℝ) :
    total (fun i => a i + d) (fun i => b i - d) = total a b := by
  have move : (∑ i, v (rotations i)) = ∑ i, v (reflections i) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact recoupling
  simp only [total,add_smul,sub_smul,sum_add_distrib,sum_sub_distrib,← smul_sum,move]
  abel

theorem same_iff (a b a' b' : Coeff) :
    total a b = total a' b' ↔
    ∃ d : ℝ, (∀ i, a' i = a i + d) ∧ (∀ i, b' i = b i - d) := by
  constructor
  · intro e
    have eq (i j : Site) : a i + b j = a' i + b' j := by
      obtain ⟨l,r,x,y⟩ := private_pair i j
      have h := congrFun (congrFun e (oneBit l)) (oneBit r)
      rw [cross_sum a b i j l r x y, cross_sum a' b' i j l r x y] at h
      exact neg_injective h
    exact ⟨a' 0 - a 0,fun i => by linarith only [eq i 0,eq 0 0],
      fun j => by linarith only [eq 0 j]⟩
  rintro ⟨d,x,y⟩
  rw [funext x,funext y,shift]

/-- Fixing even one coefficient, including setting it to zero, removes
the entire ambiguity. In particular the five Rumer pairings are independent. -/
theorem proper (a b a' b' : Coeff)
    (agree : (∃ i, a i = a' i) ∨ (∃ j, b j = b' j))
    (eq : total a b = total a' b') : a = a' ∧ b = b' := by
  obtain ⟨d,x,y⟩ := (same_iff ..).mp eq
  have zero : d = 0 := by
    rcases agree with ⟨i,h⟩ | ⟨i,h⟩
    · linarith only [h,x i]
    linarith only [h,y i]
  subst d
  exact ⟨funext fun i => by simpa using (x i).symm,funext fun i => by simpa using (y i).symm⟩

/-- Under interchange symmetry of the two Kekulé coefficients, there
is a representation of this same vector with both coefficients zero. -/
theorem erase_kekule (a b : Coeff) (h : a 0 = a 1) :
    ∃ a' b' : Coeff, a' 0 = 0 ∧ a' 1 = 0 ∧ total a' b' = total a b :=
  ⟨fun i => a i + -a 0,fun i => b i - -a 0,by simp,by simp [h],shift a b (-a 0)⟩

assert_kernel_only private_pair
assert_kernel_only cross_sum
assert_kernel_only shift
assert_kernel_only same_iff
assert_kernel_only proper
assert_kernel_only erase_kekule
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzene
