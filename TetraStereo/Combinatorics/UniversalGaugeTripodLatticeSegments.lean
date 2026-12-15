import TetraStereo.Combinatorics.UniversalGaugeTripodLattice

/-!
# No bond crossings in the diamond lattice

Distinct vertices in the same layer differ by at least two in some
coordinate. A bond costs exactly one per coordinate. Applying both
parity constraints leaves just endpoint incidences or identical bonds.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
noncomputable section

def stick (p u : Index) (s : ℝ) := A u + s • (B p - A u)

@[simp] theorem stick_zero (p u : Index) : stick p u 0 = A u := by simp [stick]
@[simp] theorem stick_one (p u : Index) : stick p u 1 = B p := by simp [stick]

variable {p q u v : Index} {s t : ℝ}

private theorem axis_coord (a : Branch) (j : Fin 3) : |axis a j| = 1 := by
  cases a with
  | none => fin_cases j <;> norm_num [axis,top,Matrix.cons_val_two]
  | some a => fin_cases a <;> fin_cases j <;> norm_num [axis,ray,Matrix.cons_val_two]

theorem Near.bounds (h : Near p u) (hs : s ∈ Set.Icc (0:ℝ) 1) (j : Fin 3) :
    |stick p u s j - A u j| ≤ s ∧ |stick p u s j - B p j| ≤ 1-s := by
  have bound : |B p j - A u j| = 1 := by
    obtain ⟨a,rfl⟩ := h
    rw [← PiLp.sub_apply,B_sub_A,axis_coord]
  simp only [stick,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,add_sub_cancel_left]
  rw [abs_mul,abs_of_nonneg hs.1,bound,mul_one]
  refine ⟨le_rfl,?_⟩
  rw [show A u j + s*(B p j - A u j) - B p j = (s-1)*(B p j - A u j) by ring,
    abs_mul,bound,mul_one,abs_of_nonpos (sub_nonpos.mpr hs.2),neg_sub]

private theorem same_site {d : ℝ} (h : ∀ j, |A u j - A v j| ≤ d) (small : d < 2) : u = v := by
  apply linear_injective
  funext j
  have e := abs_lt.mp ((h j).trans_lt small)
  rw [A_apply,A_apply] at e
  have l : -1 < linear u j - linear v j := by
    exact_mod_cast (show -1 < (linear u j:ℝ) - linear v j by linarith)
  have r : linear u j - linear v j < 1 := by
    exact_mod_cast (show (linear u j:ℝ) - linear v j < 1 by linarith)
  omega

theorem Near.intersection (h : Near p u) (k : Near q v)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : stick p u s = stick q v t) :
    (u = v ∨ s = 1 ∧ t = 1) ∧ (p = q ∨ s = 0 ∧ t = 0) := by
  have a := hs.1
  have b := hs.2
  have c := ht.1
  have d := ht.2
  constructor
  · by_cases small : s+t < 2
    · left
      refine same_site (fun j => ?_) small
      obtain ⟨l,r⟩ := abs_le.mp (h.bounds hs j).1
      obtain ⟨l',r'⟩ := abs_le.mp (k.bounds ht j).1
      rw [eq] at l r
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact .inr ⟨by linarith,by linarith⟩
  by_cases small : (1-s)+(1-t) < 2
  · left
    refine same_site (fun j => ?_) small
    obtain ⟨l,r⟩ := abs_le.mp (h.bounds hs j).2
    obtain ⟨l',r'⟩ := abs_le.mp (k.bounds ht j).2
    rw [eq] at l r
    simp only [B,PiLp.add_apply] at l r l' r'
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact .inr ⟨by linarith,by linarith⟩

theorem Near.separated (h : Near p u) (k : Near q v) (hp : p ≠ q) (hu : u ≠ v) :
    Separated (A u) (B p) (A v) (B q) := by
  intro s t hs ht eq
  obtain ⟨l,r⟩ := h.intersection k hs ht eq
  exact one_ne_zero ((l.resolve_left hu).1.symm.trans (r.resolve_left hp).1)

def cap (u : Index) (j : Color) := u - e j

theorem cap_near (u : Index) (j : Color) : Near (cap u j) u :=
  ⟨some j,(sub_add_cancel _ _).symm⟩

theorem tip_stick (K : ℕ) (ρ : ℝ) (i : ℕ) (j : Color) :
    tip K ρ i j = stick (cap (coord K i) j) (coord K i) ρ := by
  have v (u : Index) : B (cap u j) - A u = ray j := by
    have eq := B_sub_A (cap u j) (some j)
    rwa [offset,cap,sub_add_cancel] at eq
  rw [stick,v,A_coord,tip]

/-- A shortened bond from a different A site misses the entire second
bond, even when the two extended bonds share a B endpoint. -/
theorem Near.shortened (h : Near p u) (k : Near q v) (hu : u ≠ v)
    {ρ : ℝ} (hr : ρ ∈ Set.Ico (0:ℝ) 1) :
    Separated (A u) (stick p u ρ) (A v) (B q) := by
  intro s t hs ht eq
  change A u + s • (stick p u ρ - A u) = stick q v t at eq
  rw [stick,add_sub_cancel_left,smul_smul] at eq
  have bound := (mul_le_of_le_one_left hr.1 hs.2).trans_lt hr.2
  have hs' : s*ρ ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hs.1 hr.1,bound.le⟩
  exact bound.ne (((h.intersection k hs' ht eq).1.resolve_left hu).1)

assert_kernel_only Near.bounds
assert_kernel_only Near.intersection
assert_kernel_only Near.separated
assert_kernel_only cap_near
assert_kernel_only tip_stick
assert_kernel_only Near.shortened
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
