import TetraStereo.Combinatorics.FourBase

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

/-- Two anonymized totals. The odd part is read against a single common
    reference, itself averaged over all sites. -/
def pair (f : Grid p q → ℝ) (z : Grid p q) : ℝ × ℝ :=
  (f z + f (rev z), (mass z - mass (rev z)) * (f z - f (rev z)))

structure Report where
  weight : ℝ
  pairs : ℝ
  cubes : ℝ × ℝ
  rowD : ℝ × ℝ
  rowN : ℝ × ℝ
  colD : ℝ × ℝ
  colN : ℝ × ℝ

def readout (z : Grid p q) : Report where
  weight := (mass z - mass (rev z))^2
  pairs := energy z + energy (rev z)
  cubes := pair cube z
  rowD := pair den z
  rowN := pair num z
  colD := pair (fun x => den (tr x)) z
  colN := pair (fun x => num (tr x)) z

@[simp] theorem pair_rev (f : Grid p q → ℝ) (z : Grid p q) : pair f (rev z) = pair f z := by
  unfold pair
  rw [rev_rev,add_comm]
  congr 1
  ring

@[simp] theorem readout_rev (z : Grid p q) : readout (rev z) = readout z := by
  unfold readout
  rw [rev_rev,add_comm (energy (rev z)),pair_rev,pair_rev,pair_rev,pair_rev,pair_rev,
    sub_sq_comm (mass (rev z))]

variable {x y : Grid p q}

theorem align (h : readout x = readout y) :
    mass x = mass y ∨ mass x = mass (rev y) := by
  have e : (mass x - mass (rev x))^2 = (mass y - mass (rev y))^2 := congrArg Report.weight h
  rw [mass_rev,mass_rev] at e
  rw [mass_rev]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with g|g
  · left; linarith
  · right; linarith

theorem energy_rev (x : Grid p q) :
    energy (rev x) = (p:ℝ)*q^2-2*q*mass x+energy x := by
  have f (i : Fin p) : row (rev x) i ^ 2 =
      (q:ℝ)^2 - 2*q*row x i + row x i^2 := by rw [row_rev]; ring
  unfold energy mass
  simp only [f,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem read_energy (h : readout x = readout y) (w : mass x = mass y) : energy x = energy y := by
  have e : energy x + energy (rev x) = energy y + energy (rev y) := congrArg Report.pairs h
  rw [energy_rev,energy_rev,w] at e
  linarith

theorem pair_eq {f : Grid p q → ℝ} (h : pair f x = pair f y)
    (w : mass x = mass y) (unbal : 2*mass x ≠ (p:ℝ)*q) : f x = f y := by
  have u : f x + f (rev x) = f y + f (rev y) := congrArg Prod.fst h
  have t : (mass x - mass (rev x))*(f x - f (rev x)) =
      (mass y - mass (rev y))*(f y - f (rev y)) := congrArg Prod.snd h
  rw [mass_rev,mass_rev,← w] at t
  have nz : mass x - ((p:ℝ)*q - mass x) ≠ 0 := by intro g; apply unbal; linarith
  have e := mul_left_cancel₀ nz t
  linarith

theorem read_levels (h : readout x = readout y) (w : mass x = mass y)
    (unbal : 2*mass x ≠ (p:ℝ)*q) :
    level x = level y ∧ level (tr x) = level (tr y) := by
  unfold level
  exact ⟨congrArg₂ (· / ·) (pair_eq (f := num) (congrArg Report.rowN h) w unbal)
      (pair_eq (f := den) (congrArg Report.rowD h) w unbal),
    congrArg₂ (· / ·) (pair_eq (f := fun z => num (tr z)) (congrArg Report.colN h) w unbal)
      (pair_eq (f := fun z => den (tr z)) (congrArg Report.colD h) w unbal)⟩

end
end TetraStereo.Four
