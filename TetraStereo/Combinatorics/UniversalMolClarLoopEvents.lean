import TetraStereo.Combinatorics.UniversalMolClarLoopStates

/-! # A rare two-axis event and the exact one-site obstruction

The two X+ overlaps give a coefficient 1/2 on each physical
configuration. We compute the joint probability, including the 48
specified spectator outcomes. The one-site obstruction permits an
arbitrary matrix on the chosen site and diagonal spectators.
-/
namespace TetraStereo.Clar.Circle
open Finset Quantum Bonds
open scoped Classical ComplexConjugate
noncomputable section

def observed (l r : Bool) : State := pack.symm (bitAt 10 l,bitAt 8 r)
def plus_event (u : ℂ) :=
  Complex.normSq ((∑ l : Bool, ∑ r : Bool, psi u (observed l r)) / 2)

theorem sign_observed (l r : Bool) :
    signed (observed l r) = if l then (-1:ℂ) else 1 := by
  rw [signed,prod_eq_single_of_mem (10:Site) (mem_univ _)]
  · simp [observed,pack,bitAt]
  · intro j _ ne
    simp [observed,pack,bitAt,ne]

theorem observed_entry (u : ℂ) (l r : Bool) :
    psi u (observed l r) = scalar * signedPair u l r := by
  rw [psi_eq,sign_observed]
  simp only [raw,observed,Equiv.apply_symm_apply,signedPair,mul_assoc]

theorem spectator (u : ℂ) : plus_event u =
    Complex.normSq (1-u) / (4 * 2^25 * (23/8)) := by
  obtain ⟨a,b,c,d⟩ := four u
  have e : (∑ l : Bool, ∑ r : Bool, psi u (observed l r)) = scalar * (1-u) := by
    simp [observed_entry,a,b,c,d]
    ring
  rw [plus_event,e,Complex.normSq_div,map_mul,scalar_norm]
  norm_num [denominator]
  ring

theorem plus_coordinate (u : ℂ) (hu : u * conj u = 1) :
    plus_event u = (1-u.re) / (2 * denominator) := by
  have e := congrArg Complex.re hu
  simp [Complex.mul_re] at e
  have k : Complex.normSq (1-u) = 2*(1-u.re) := by
    simp [Complex.normSq_apply]
    nlinarith
  rw [spectator,k]
  unfold denominator
  ring

theorem plus_iff {u v : ℂ} (hu : u * conj u = 1) (hv : v * conj v = 1) :
    plus_event u = plus_event v ↔ v = u ∨ v = conj u := by
  rw [plus_coordinate u hu,plus_coordinate v hv,div_left_inj' (by norm_num [denominator])]
  constructor
  · intro e
    have x : v.re = u.re := (sub_right_injective e).symm
    have y := congrArg Complex.re hu
    have z := congrArg Complex.re hv
    simp [Complex.mul_re,x] at y z
    have s : v.im ^ 2 = u.im ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with w|w
    · exact .inl (Complex.ext x w)
    · exact .inr (Complex.ext x w)
  · rintro (rfl|rfl) <;> simp

theorem physical_count (u : ℂ) (x : State) (h : psi u x ≠ 0) :
    ∑ k, (x k).toNat = 25 := by
  have n : raw u x ≠ 0 := right_ne_zero_of_mul ((psi_eq u x).symm ▸ h : scalar * signed x * raw u x ≠ 0)
  obtain ⟨g⟩ := line_space u
  have ne : MvPolynomial.eval (pt (flipped x)) (line u) ≠ 0 := by
    rw [line_eval]
    exact n
  obtain ⟨p,_,hp⟩ := g.compatible _ ne
  have eq := balance hp
  change (∑ j : Site, (x (.inl j)).toNat) = ∑ j : Site, (!(x (.inr j))).toNat at eq
  rw [Fintype.sum_sum_type,eq,← sum_add_distrib]
  have e (i : Site) : (!(x (.inr i))).toNat + (x (.inr i)).toNat = 1 := by
    cases x (.inr i) <;> rfl
  simp [e,Site]

theorem unique_bit {u : ℂ} {x y : State} (i : Position) (a : psi u x ≠ 0)
    (b : psi u y ≠ 0) (e : ∀ j, j ≠ i → x j = y j) : x = y := by
  have h := (physical_count _ _ a).trans (physical_count _ _ b).symm
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun k => (y k).toNat) (mem_univ i)] at h
  have k : (∑ j ∈ univ.erase i, (x j).toNat) = ∑ j ∈ univ.erase i, (y j).toNat :=
    sum_congr rfl fun j hj => congrArg Bool.toNat (e j (mem_erase.mp hj).1)
  rw [k] at h
  have b' := Nat.add_right_cancel h
  funext j
  by_cases same : j = i
  · subst j
    cases ex : x i <;> cases ey : y i <;> simp [ex,ey] at b' ⊢
  exact e _ same

theorem one_site {u : ℂ} (hu : u * conj u = 1) (i : Position) (O : Obs State)
    (off : ∀ x y, O x y ≠ 0 → ∀ j, j ≠ i → x j = y j) :
    read (ensemble u) O = read (ensemble 1) O := by
  have zero (v : ℂ) (x y : State) (ne : x ≠ y) (h : O x y ≠ 0) :
      Inertia.gram (ensemble v) x y = 0 := by
    have z : psi v x = 0 ∨ psi v y = 0 := by
      by_contra! b
      exact ne (unique_bit i b.1 b.2 (off x y h))
    rcases z with a|a <;> simp [Inertia.gram,ensemble,vector,a]
  unfold Quantum.read Quantum.pair
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases eq : x = y
  · rw [eq,same_z u hu y]
  by_cases h : O x y = 0
  · simp [h]
  rw [zero u x y eq h,zero 1 x y eq h]

theorem one_product {u : ℂ} (hu : u * conj u = 1) (i : Position) (M : Position → Obs Bool)
    (off : ∀ j, j ≠ i → Diagonal (M j)) :
    read (ensemble u) (tens M) = read (ensemble 1) (tens M) := by
  refine one_site hu i _ ?_
  intro x y h j n
  by_contra e
  exact h (prod_eq_zero (mem_univ j) (off j n _ _ e))

assert_kernel_only spectator
assert_kernel_only plus_iff
assert_kernel_only physical_count
assert_kernel_only one_site
assert_kernel_only one_product
end
end TetraStereo.Clar.Circle
