import TetraStereo.Combinatorics.FourLawQFlat
import Mathlib.Algebra.MonoidAlgebra.Basic

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Multiplier
open Select
open scoped Classical
variable {n : ℕ} [NeZero n]

abbrev R (n : ℕ) := AddMonoidAlgebra ℤ (ZMod n)
def bundle (f : ZMod n → ℤ) : R n := Finsupp.equivFunOnFinite.symm f
def allSites (n : ℕ) [NeZero n] : R n := bundle (fun _ => 1)

theorem bundle_at (f : ZMod n → ℤ) (i : ZMod n) : bundle f i = f i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) i

theorem conv (A B : R n) (g : ZMod n) : (A*B) g = ∑ i, A i * B (-i+g) := by
  rw [AddMonoidAlgebra.mul_apply_left,Finsupp.sum_fintype _ _ (by simp)]

theorem all_at (g : ZMod n) : allSites n g = 1 := bundle_at (fun _ => 1) g

omit [NeZero n] in
theorem scale_at (c : ℤ) (A : R n) (i : ZMod n) : (c • A) i = c * A i := rfl

theorem times_all (A : R n) : A * allSites n = (∑ i, A i : ℤ) • allSites n := by
  apply AddMonoidAlgebra.ext
  intro i
  simp only [conv,scale_at,all_at,mul_one]

def perm (u : Dir n) : ZMod n ≃+ ZMod n where
  toEquiv := u.mulRight
  map_add' := fun a b => add_mul a b u.val

def move (u : Dir n) := AddMonoidAlgebra.domCongr ℤ ℤ (perm u)

omit [NeZero n] in
theorem move_at (u : Dir n) (A : R n) (i : ZMod n) :
    move u A i = A (i*(u⁻¹).val) := by
  unfold move
  rw [AddMonoidAlgebra.domCongr_apply]
  rfl

omit [NeZero n] in
theorem move_one (A : R n) : move 1 A = A := by
  apply AddMonoidAlgebra.ext;intro i;simp [move_at]

omit [NeZero n] in
theorem move_neg (A : R n) (i : ZMod n) : move (-1) A i = A (-i) := by
  simp [move_at]

omit [NeZero n] in
theorem move_move (a b : Dir n) (A : R n) : move a (move b A) = move (a*b) A := by
  apply AddMonoidAlgebra.ext
  intro i
  simp [move_at,mul_assoc,mul_comm]

theorem move_all (a : Dir n) : move a (allSites n) = allSites n := by
  apply AddMonoidAlgebra.ext;intro i;rw [move_at,all_at,all_at]

assert_kernel_only conv

end Multiplier
end Spectral

end Law

end
end TetraStereo.Four
