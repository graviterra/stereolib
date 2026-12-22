import TetraStereo.Combinatorics.FourLawFreeRoots
import Mathlib.Algebra.BigOperators.Fin

/-! Two applications of free-slot interpolation. Five free positions give the
entire first diagonal of three power sums. Three free positions recover
moments of a translation coordinate against two differences. -/

namespace TetraStereo.Four.Midpoint.Free
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)} {u : ZMod p}

private def scaled (u : ZMod p) (i j k l m : ℕ) (z : Six (ZMod p)) : Six (ZMod p) :=
  ((z.1.1,u^i*z.1.2),(u^j*z.2.1.1,u^k*z.2.1.2),(u^l*z.2.2.1,u^m*z.2.2.2))

private theorem rescale5 (nu : u ≠ 0) (sym : dilate u X = X) (i j k l m : ℕ)
    (f : Six (ZMod p) → K p) :
    (∑ z ∈ tuples X, f (scaled u i j k l m z)) = ∑ z ∈ tuples X, f z := by
  simp only [tuples,sum_product,scaled]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ y ∈ X, ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X,
        f ((x,y),(u^j*a,u^k*b),(u^l*c,u^m*d)) :=
      rescale nu sym i (fun y => ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X,
        f ((x,y),(u^j*a,u^k*b),(u^l*c,u^m*d)))
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      calc
        _ = ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X, f ((x,y),(a,u^k*b),(u^l*c,u^m*d)) :=
          rescale nu sym j (fun a => ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X,
            f ((x,y),(a,u^k*b),(u^l*c,u^m*d)))
        _ = _ := by
          refine sum_congr rfl fun a _ => ?_
          calc
            _ = ∑ b ∈ X, ∑ c ∈ X, ∑ d ∈ X, f ((x,y),(a,b),(u^l*c,u^m*d)) :=
              rescale nu sym k (fun b => ∑ c ∈ X, ∑ d ∈ X, f ((x,y),(a,b),(u^l*c,u^m*d)))
            _ = _ := by
              refine sum_congr rfl fun b _ => ?_
              calc
                _ = ∑ c ∈ X, ∑ d ∈ X, f ((x,y),(a,b),(c,u^m*d)) :=
                  rescale nu sym l (fun c => ∑ d ∈ X, f ((x,y),(a,b),(c,u^m*d)))
                _ = _ := sum_congr rfl fun c _ =>
                  rescale nu sym m (fun d => f ((x,y),(a,b),(c,d)))

private theorem test (tie : SixCounts X Y) (nu : u ≠ 0) (sx : dilate u X = X)
    (sy : dilate u Y = Y) (i j k l m : ℕ) (f : Six (ZMod p) → K p)
    (inv : ∀ a v, v ≠ 0 → ∀ z,
      f (scaled u i j k l m (act a v z)) = f (scaled u i j k l m z)) :
    (∑ z ∈ tuples X, f z) = ∑ z ∈ tuples Y, f z := by
  rw [← rescale5 nu sx i j k l m, ← rescale5 nu sy i j k l m]
  exact tie.data _ inv

local notation "cst" => Polynomial.C

theorem first (tie : SixCounts X Y) (cen : Centered X Y)
    (nu : u ≠ 0) (sx : dilate u X = X) (many : p-1 < (orderOf u)^5)
    (i j k : ℕ) (bal : i+j+k=p-1) :
    S X i * S X j * S X k = S Y i * S Y j * S Y k := by
  have sy := (tie.stabilizer nu cen.cx cen.cy).mp sx
  have hn : p-1 < p := Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
  have one (t : ZMod p) :
      (∑ z ∈ tuples X, (z.1.2*t+z.2.1.1)^(j+k)*z.1.1^i) =
       ∑ z ∈ tuples Y, (z.1.2*t+z.2.1.1)^(j+k)*z.1.1^i := by
    let v : Fin 5 → ZMod p := ![t,1,0,0,0]
    let w := perturb v
    let b (z : Six (ZMod p)) : K p :=
      cst z.1.2*w 0 + cst z.2.1.1*w 1 + cst z.2.1.2*w 2 +
        cst z.2.2.1*w 3 + cst z.2.2.2*w 4
    have e (z : Six (ZMod p)) : eval 0 (b z) = z.1.2*t+z.2.1.1 := by
      simp [b,w,perturb,v,eval_add,eval_mul]
    have src := free_slots (tuples X) (tuples Y) (fun z => z.1.1) (fun _ => 1) b u v
      many hn (show i ≤ p-1 by omega)
    have eq := src (by
      intro r
      apply test tie nu sx sy (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val
      intro a q hq z
      let F (z : Six (ZMod p)) := cst z.1.1 * rootsFor u v r + b z
      let L := scaled u (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val
      have f : F (L (act a q z)) = F (L z) * cst q := by
        simp only [F,b,L,scaled,act,map_add,map_mul,rootsFor,Fin.sum_univ_succ,
          Finset.univ_eq_empty,Finset.sum_empty,w]
        ring!
      change F (L (act a q z))^(p-1)*cst 1 = F (L z)^(p-1)*cst 1
      rw [f,mul_pow,← map_pow,ZMod.pow_card_sub_one_eq_one hq,map_one,mul_one])
    simpa only [e,mul_one,show p-1-i = j+k by omega,mul_comm] using eq
  have coef := extract (tuples X) (tuples Y) (fun z => z.1.2) (fun z => z.2.1.1)
    (fun z => z.1.1^i) id Function.injective_id
    (show j+k < Fintype.card (ZMod p) by rw [ZMod.card]; omega) one (Nat.le_add_right j k)
  have h := mul_right_cancel₀ (choose_ne (Nat.le_add_right j k) (show j+k<p by omega)) coef
  have split (Z : Finset (ZMod p)) :
      (∑ z ∈ tuples Z, z.1.2^j*z.2.1.1^(j+k-j)*z.1.1^i) =
      (Z.card : ZMod p)^3 * (S Z i*S Z j*S Z k) := by
    rw [show S Z i*S Z j*S Z k = S Z k*S Z j*S Z i by ring]
    simp only [tuples,sum_product,Nat.add_sub_cancel_left,sum_const,nsmul_eq_mul,S,
      card_product,Nat.cast_mul,sum_mul,mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  rw [split,split,← cen.size] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (size_ne cen)) h

def mixed (X : Finset (ZMod p)) (i r s : ℕ) : ZMod p :=
  ∑ c ∈ X, ∑ a ∈ X, ∑ b ∈ X, c^i*((a-c)^r*(b-c)^s)

theorem second (tie : SixCounts X Y) (cen : Centered X Y)
    (nu : u ≠ 0) (sx : dilate u X = X)
    (i r s : ℕ) (many : i < (orderOf u)^3) (hi : i < p) (bal : i+(r+s)=2*(p-1)) :
    mixed X i r s = mixed Y i r s := by
  have sy := (tie.stabilizer nu cen.cx cen.cy).mp sx
  let v : Fin 3 → ZMod p := fun _ => 0
  let b (z : Six (ZMod p)) : K p := cst z.2.1.2*perturb v 0 +
    cst z.2.2.1*perturb v 1 + cst z.2.2.2*perturb v 2
  let w (z : Six (ZMod p)) : ZMod p := (z.1.2-z.1.1)^r*(z.2.1.1-z.1.1)^s
  have src := free_slots (tuples X) (tuples Y) (fun z => z.1.1) w b u v many hi le_rfl
  have h := src (by
    intro d
    apply test tie nu sx sy 0 0 (d 0).val (d 1).val (d 2).val
    intro a q hq z
    let F (z : Six (ZMod p)) := cst z.1.1 * rootsFor u v d + b z
    let L := scaled u 0 0 (d 0).val (d 1).val (d 2).val
    have f : F (L (act a q z)) = F (L z) * cst q := by
      simp only [F,b,L,scaled,act,map_add,map_mul,rootsFor,Fin.sum_univ_succ,
        Finset.univ_eq_empty,Finset.sum_empty]
      ring!
    have g : w (L (act a q z)) = w (L z)*q^(r+s) := by
      simp only [w,L,scaled,act,pow_zero,one_mul,add_sub_add_left_eq_sub,← sub_mul,
        mul_pow,pow_add]
      ring
    change F (L (act a q z))^i*cst (w (L (act a q z))) = F (L z)^i*cst (w (L z))
    rw [f,g,mul_pow,map_mul,mul_mul_mul_comm,← map_pow,← map_mul,← pow_add,bal,
      Nat.mul_comm 2,pow_mul,ZMod.pow_card_sub_one_eq_one hq,one_pow,map_one,mul_one])
  have split (Z : Finset (ZMod p)) :
      (∑ z ∈ tuples Z, z.1.1^i*(eval 0 (b z))^(i-i)*w z) =
       (Z.card : ZMod p)^3 * mixed Z i r s := by
    simp only [tuples,sum_product,Nat.sub_self,pow_zero,mul_one,sum_const,nsmul_eq_mul,
      w,mixed,mul_sum,card_product,Nat.cast_mul]
    exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [split,split,← cen.size] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (size_ne cen)) h

assert_kernel_only first
assert_kernel_only second
end
end TetraStereo.Four.Midpoint.Free
