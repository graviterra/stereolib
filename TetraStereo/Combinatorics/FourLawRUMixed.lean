import TetraStereo.Combinatorics.FourLawRUWeighted

/-! Known entries from six-site ties and modular pair moments. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
open Law.Spectral Law.Spectral.Select
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool}

def wt6 (r i j s : ℕ) (z : Six (ZMod p)) : ZMod p :=
  (z.1.1-z.1.2)^(2*i) * (z.2.1.1-z.2.1.2)^(2*j) *
    ((z.1.1+z.1.2)-(z.2.1.1+z.2.1.2))^(2*r) * (z.2.2.1-z.2.2.2)^(2*s)

theorem total6 (A : Finset (ZMod p)) (r i j s : ℕ) :
    ∑ z ∈ tuples A, wt6 r i j s z = entry A r i j * U A s 0 := by
  simp only [tuples,sum_product,wt6,entry,U,pow_zero,mul_one,sum_mul]
  simp only [mul_sum]

theorem mixed_match (tie : Tie6 x y) {r i j s : ℕ}
    (balance : p-1 ∣ 2*i+2*j+2*r+2*s) :
    entry (ones x) r i j * U (ones x) s 0 =
    entry (ones y) r i j * U (ones y) s 0 := by
  rw [← total6, ← total6]
  apply transfer tie
  intro a u z
  have sub (b c : ZMod p) : gridPerm a u b - gridPerm a u c = (b-c)*u.val := by
    change a+b*u.val-(a+c*u.val)=_
    ring
  have four (b c d e : ZMod p) :
      (gridPerm a u b + gridPerm a u c) - (gridPerm a u d + gridPerm a u e) =
      ((b+c)-(d+e))*u.val := by
    change (a+b*u.val + (a+c*u.val))-(a+d*u.val+(a+e*u.val))=_
    ring
  have e : u.val^(2*i+2*j+2*r+2*s) = 1 := by
    obtain ⟨m,eq⟩ := balance
    rw [eq,pow_mul,ZMod.pow_card_sub_one_eq_one u.ne_zero,one_pow]
  calc
    _ = wt6 r i j s z * u.val^(2*i+2*j+2*r+2*s) := by
      simp only [wt6,move,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,sub,four,mul_pow,pow_add]
      ring
    _ = _ := by rw [e,mul_one]

def Aligned (x y : ZMod p → Bool) := ∀ i, U (ones x) i 0 = U (ones y) i 0
def Visible (x : ZMod p → Bool) (r i j : ℕ) :=
  ∃ s, p-1 ∣ 2*i+2*j+2*r+2*s ∧ U (ones x) s 0 ≠ 0

theorem recover (tie : Tie6 x y) (aligned : Aligned x y) {r i j : ℕ}
    (h : Visible x r i j) : entry (ones x) r i j = entry (ones y) r i j := by
  obtain ⟨s,bal,nz⟩ := h
  have eq := mixed_match (s := s) (r := r) (i := i) (j := j) tie bal
  rw [← aligned s] at eq
  exact mul_right_cancel₀ nz eq

theorem block_complete {I J : Type} {r : ℕ} {left right : Bool} {i : I → ℕ} {j : J → ℕ}
    (tie : Tie6 x y) (aligned : Aligned x y) (hr : 0 < r)
    (hl : left = true → ∀ a, U (ones x) (i a) 0 = 0)
    (hv : right = true → ∀ b, U (ones x) (j b) 0 = 0)
    (all : ∀ a b, Known (window r left right) (block (ones x) r i j)
      (fun a b => Visible x r (i a) (j b)) a b) :
    block (ones x) r i j = block (ones y) r i j := by
  have k : Factors (window r left right) (block (ones y) r i j) :=
    factor_block _ hr (fun h a => (aligned _).symm.trans (hl h a))
      (fun h b => (aligned _).symm.trans (hv h b))
  exact Matrix.ext fun a b => sound (factor_block _ hr hl hv) k
    (fun _ _ h => recover tie aligned h) (all a b)

assert_kernel_only mixed_match
assert_kernel_only block_complete
#print axioms block_complete
end
end TetraStereo.Four.Completion
