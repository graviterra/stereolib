import TetraStereo.Combinatorics.FourLawQFrob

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

def Powers (n h : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ h → ∀ t : Dir n,
    ∃ (l : Dir n) (k : ℕ), l.val = (q : ZMod n) ∧ (t^2).val = (q : ZMod n)^k

omit [NeZero n] in
theorem cancel {q : ℕ} (hq : 0 < q) (A B : R n)
    (e : (q:ℤ) • A = (q:ℤ) • B) : A = B := by
  apply AddMonoidAlgebra.ext
  intro i
  have g := congrArg (fun z : R n => z i) e
  exact mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0) g

/-- Divide the whole family together. Its composition law survives
division, including a repeated prime in the denominator. -/
theorem divide_all (h : ℕ) (pos : 0 < h) (pow : Powers n h)
    (A : Dir n → R n) (link : ∀ u, A u * move (u^2) (A u) = (h:ℤ) • A (u^2)) :
    ∀ u i, (h:ℤ) ∣ A u i := by
  induction h using Nat.strong_induction_on generalizing A with
  | h h ih =>
    by_cases one : h = 1
    · simp [one]
    obtain ⟨q,hq,dvd⟩ := Nat.exists_prime_and_dvd one
    haveI : Fact q.Prime := ⟨hq⟩
    have step (u : Dir n) (i : ZMod n) : (q:ℤ) ∣ A u i := by
      obtain ⟨l,k,hl,hk⟩ := pow q hq dvd u
      refine reduced (A u) _ l hl k hk ?_ i
      rw [link,map_zsmul]
      have he : (h:ℤ) • reduce n q (A (u^2)) = 0 := by
        apply AddMonoidAlgebra.ext
        intro j
        change (h:ℤ) • (reduce n q (A (u^2)) j) = (0 : ZMod q)
        rw [zsmul_eq_mul,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr dvd,zero_mul]
      exact he
    choose b hb using step
    let B : Dir n → R n := fun u => bundle (b u)
    have dec (u) : A u = (q:ℤ) • B u := by
      apply AddMonoidAlgebra.ext;intro i
      rw [scale_at,show B u i = b u i from bundle_at _ _,hb]
    obtain ⟨m,rfl⟩ := dvd
    have small : m < q*m := by
      have mpos : 0 < m := Nat.pos_of_mul_pos_left pos
      exact lt_mul_of_one_lt_left mpos hq.one_lt
    have law (u) : B u * move (u^2) (B u) = (m:ℤ) • B (u^2) := by
      have e := link u
      rw [dec u,dec (u^2),map_zsmul,smul_mul_assoc,mul_smul_comm,Nat.cast_mul,
        mul_smul,smul_comm (m:ℤ)] at e
      exact cancel hq.pos _ _ (cancel hq.pos _ _ e)
    have recur := ih m small (Nat.pos_of_mul_pos_left pos) (fun r hr d => pow r hr (dvd_mul_of_dvd_right d _)) B law
    intro u i
    rw [dec,scale_at,Nat.cast_mul]
    exact mul_dvd_mul_left _ (recur u i)

assert_kernel_only divide_all

end Multiplier
end Spectral

end Law

end
end TetraStereo.Four
