import TetraStereo.Combinatorics.UniversalSpinFilter
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Weighted site permutations and twisted moments

A basis configuration fixed by a site permutation is exactly one local
state per cycle. Fixed points count as cycles. For spin one half the local
alphabet has two elements and a pair exchange is (2 swap - 1)/4.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn
open Module LinearMap Equiv
variable {I : Type} [Fintype I] {D : Type}

def cycles (g : Perm I) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid g))

private theorem constant_on (g : Perm I) (x : I → D) (hx : x ∘ (g⁻¹ : Perm I) = x)
    {i j : I} (h : g.SameCycle i j) : x i = x j := by
  obtain ⟨n,bound,rfl⟩ := h.inv.exists_pow_eq'
  clear h bound
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, show x (g⁻¹ ((g⁻¹ ^ n) i)) = x ((g⁻¹ ^ n) i) from congrFun hx _, ih]

/-- An explicit bijection between fixed configurations and labels on cycles. -/
def cycleEquiv (g : Perm I) :
    {x : I → D // x ∘ (g⁻¹ : Perm I) = x} ≃ (Quotient (Perm.SameCycle.setoid g) → D) where
  toFun x := Quotient.lift x.val (fun _ _ => constant_on g _ x.property)
  invFun y := ⟨fun i => y (Quotient.mk _ i), by
    funext i
    exact congrArg y (Quotient.sound ((Perm.SameCycle.refl g i).symm_apply_left))⟩
  left_inv _ := rfl
  right_inv y := by
    funext q
    exact Quotient.inductionOn q (fun _ => rfl)

variable [Fintype D] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem site_trace (B : Basis (I → D) ℂ V) (g : Perm I) (U : Module.End ℂ V)
    (act : ∀ x, U (B x) = B (x ∘ (g⁻¹ : Perm I))) :
    trace ℂ V U = (Fintype.card D : ℂ) ^ cycles g := by
  classical
  let P := fun x : I → D => x ∘ (g⁻¹ : Perm I) = x
  have eq : Nat.card {x : I → D // P x} = Fintype.card D ^ cycles g := by
    rw [Nat.card_congr (cycleEquiv (D := D) g), Nat.card_fun, Nat.card_eq_fintype_card]
    rfl
  calc
    _ = ∑ x : I → D, if P x then (1 : ℂ) else 0 := by
      rw [trace_eq_matrix_trace ℂ B, Matrix.trace]
      apply Finset.sum_congr rfl
      intro x _
      simp [Matrix.diag_apply, toMatrix_apply, act, P, Finsupp.single_apply, eq_comm]
    _ = (Nat.card {x : I → D // P x} : ℂ) := by
      rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = _ := by rw [eq, Nat.cast_pow]

variable {L : Type} [Fintype L]
def cycleMoment (d : ℕ) (w : L → ℂ) (p : L → Perm I) : ℕ → Perm I → ℂ
  | 0, g => (d : ℂ) ^ cycles g
  | n+1, g => ∑ j, w j * cycleMoment d w p n (g * p j)

omit [FiniteDimensional ℂ V] in
theorem twisted_moment (B : Basis (I → D) ℂ V) (ρ : Perm I →* Module.End ℂ V)
    (act : ∀ g x, ρ g (B x) = B (x ∘ (g⁻¹ : Perm I)))
    (w : L → ℂ) (p : L → Perm I) (H : Module.End ℂ V)
    (sum : H = ∑ j, w j • ρ (p j)) (n : ℕ) (g : Perm I) :
    trace ℂ V (ρ g * H ^ n) = cycleMoment (Fintype.card D) w p n g := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero, mul_one, cycleMoment]
    exact site_trace B g (ρ g) (act g)
  | succ n ih =>
    rw [pow_succ', ← mul_assoc]
    have e : ρ g * H = ∑ j, w j • ρ (g * p j) := by
      rw [sum, Finset.mul_sum]
      simp only [map_mul, mul_smul_comm]
    rw [e, Finset.sum_mul, map_sum, cycleMoment]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, map_smul, ih, smul_eq_mul]

/-- Read a full level character from weighted products of site permutations.
The polynomial argument can be supplied once for every g. -/
def cycleReading (d : ℕ) (w : L → ℂ) (p : L → Perm I)
    (q : Polynomial ℂ) (E : ℂ) (g : Perm I) :=
  (q.eval E)⁻¹ * ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * cycleMoment d w p i g

theorem cycle_reading (B : Basis (I → D) ℂ V) (ρ : Perm I →* Module.End ℂ V)
    (act : ∀ g x, ρ g (B x) = B (x ∘ (g⁻¹ : Perm I)))
    (w : L → ℂ) (p : L → Perm I) (H : Module.End ℂ V)
    (sum : H = ∑ j, w j • ρ (p j)) (E : ℂ) (g : Perm I) :
    reading H E (ρ g) = cycleReading (Fintype.card D) w p (strip H E) E g := by
  simp only [reading, twisted_moment B ρ act w p H sum, cycleReading]

assert_kernel_only cycle_reading
assert_kernel_only site_trace
assert_kernel_only twisted_moment

end TetraStereo.Combinatorics.SpinReturn
