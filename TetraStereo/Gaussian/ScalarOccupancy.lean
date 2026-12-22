import TetraStereo.Gaussian.ShearDense
import Mathlib.Data.Real.Sqrt

/-!
# Graviterra — exterior occupancy and the original normalization

The recursive coordinate order uses the three bits (r, active, f).
The joint reading in a monomial uses (v, f, r). The middle bit of the
recursive order says that exactly one of v and f is present. We explicitly
permute the columns of each adapted frame before reading its score.
-/

noncomputable section
namespace Graviterra.Gaussian

open Shear Function
variable {N m : ℕ}

def occupancy : Site ≃ Site where
  toFun i := (i.2.1 ^^ i.2.2,i.2.2,i.1)
  invFun i := (i.2.2,i.1 ^^ i.2.1,i.2.1)
  left_inv := by rintro ⟨(_|_),(_|_),(_|_)⟩ <;> rfl
  right_inv := by rintro ⟨(_|_),(_|_),(_|_)⟩ <;> rfl

def perm (N : ℕ) (e : Site ≃ Site) : Mat N :=
  Matrix.of fun i j => if e.symm i = j then 1 else 0

theorem perm_inv (e : Site ≃ Site) : perm N e * perm N e.symm = 1 := by
  ext i j
  simp only [Matrix.mul_apply,perm,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Equiv.symm_symm,
    Equiv.apply_symm_apply,Matrix.one_apply]

theorem run_perm (e : Site ≃ Site) (x : Coords N m) (w : Word m) :
    run m (perm N e) x w = x (e.symm ∘ w) := by
  induction m with
  | zero =>
    rw [run_zero_slots]
    exact congrArg x (Subsingleton.elim _ _)
  | succ m ih =>
    obtain ⟨i,v,rfl⟩ := Fin.exists_cons w
    rw [run_succ]
    simp only [perm,Matrix.of_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    change run m (perm N e) (fun u => x (Fin.cons (e.symm i) u)) v = _
    rw [ih]
    apply congrArg x
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

def inOrder (F : Frame N) (e : Site ≃ Site) : Frame N where
  basis := F.basis * perm N e.symm
  dual := perm N e * F.dual
  right := by
    rw [mul_assoc,← mul_assoc (perm N e.symm),show perm N e.symm * perm N e = 1 from perm_inv e.symm,
      one_mul,F.right]
  left := by
    rw [mul_assoc,← mul_assoc F.dual,F.left,one_mul,perm_inv]

theorem coords_inOrder (F : Frame N) (e : Site ≃ Site) (x : Stage N m) (w : Word m) :
    (inOrder F e).coords m x w = F.coords m x (e.symm ∘ w) := by
  change run m (perm N e * F.dual) (Shear.read N m x) w = _
  rw [← run_mul,run_perm]
  rfl

def normalized (p : Test) : Test :=
  (p.1,p.2.1,p.2.2.1,Real.sqrt 2 * p.2.2.2)

theorem threshold (p : Test) (n : ℕ) :
    (normalized p).threshold (depth n) = p.2.2.2 * Real.sqrt (slots n) := by
  have e : ((slots n : ℕ) : ℝ) = 2 * ((depth n : ℝ)^2)^2 := by
    simp only [slots,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [e,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (sq_nonneg _)]
  unfold Test.threshold normalized
  dsimp only
  ring
def physical (n : ℕ) (F : Frame (depth n)) (p : Test) : Adapted (depth n) (slots n) :=
  ⟨inOrder F occupancy,(normalized p).score,(normalized p).threshold (depth n)⟩

theorem physical_mem (n : ℕ) (F : Frame (depth n)) (p : Test) (x : Core n) :
    x ∈ (physical n F p).upper ↔
    ∀ w : Word (slots n),
      (∑ j, triple p.1 p.2.1 p.2.2.1 (occupancy (w j))) / Real.sqrt (slots n) < p.2.2.2 →
        F.coords (slots n) x w = 0 := by
  have h : 0 < Real.sqrt (slots n) := by unfold slots depth; positivity
  change (∀ w, (weighted p.1 p.2.1 p.2.2.1).value w < (normalized p).threshold (depth n) →
    (inOrder F occupancy).coords (slots n) x w = 0) ↔ _
  simp only [coords_inOrder,weighted_sum,threshold,div_lt_iff₀ h]
  constructor
  · intro H w hw
    have e : occupancy.symm ∘ (occupancy ∘ w) = w := funext fun _ =>
      occupancy.symm_apply_apply _
    have a := H (occupancy ∘ w) hw
    rwa [e] at a
  intro H w hw
  apply H
  simpa only [comp_apply,Equiv.apply_symm_apply] using hw

#print axioms occupancy
#print axioms run_perm
#print axioms coords_inOrder
#print axioms threshold
#print axioms physical_mem

end Graviterra.Gaussian
end
