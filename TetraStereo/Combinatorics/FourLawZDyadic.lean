import TetraStereo.Combinatorics.FourLawZNorm

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

variable {g : G}

theorem dyadic_waves (hx : Rational x) (eq : Deck 3 x y)
    {i l : I} (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0)
    (kill : (2^a : ℕ) • s = 0) (j : ℕ) :
    Wave x y 2 (j • s) (ratio x y s i ^ j) := by
  let r := ratio x y s i
  have w := Wave.base (y := y) i ns
  have w2 : Wave x y 1 (2 • s) (r ^ 2) := by
    have t := w.mul w
    rw [← two_smul ℕ s,← sq] at t
    have e := t.compare (Wave.base l n2) (Wave.base l (hx.neg _ _ n2)) eq (by decide) (by decide)
    unfold r
    rw [e]
    exact Wave.base l n2
  have odds (b : ℕ) : Wave x y 1 ((2*b+1) • s) (r ^ (2*b+1)) := by
    induction b with
    | zero => simpa using w
    | succ b ih =>
      have t := ih.mul w2
      rw [← add_smul,← pow_add,show 2*b+1+2 = 2*(b+1)+1 by omega] at t
      have live := survives hx (by positivity : 0 < 2^a) kill ns
        (Nat.prime_two.coprime_pow_of_not_dvd (by omega : ¬2 ∣ 2*(b+1)+1))
      have e := t.compare (Wave.base i live) (Wave.base i (hx.neg _ _ live)) eq
        (by decide) (by decide)
      rw [e]
      exact Wave.base i live
  rcases Nat.even_or_odd j with ⟨b,hb⟩|⟨b,rfl⟩
  · cases b with
    | zero =>
      simp only [hb,zero_add,pow_zero,Wave,mul_one]
      exact (Probe.scalar _).raise (by decide)
    | succ b =>
      have v := (odds b).mul (odds 0)
      rw [← add_smul,← pow_add,show 2*b+1+(2*0+1) = j by omega] at v
      exact v
  exact Probe.raise (odds b) (by decide)

theorem from_powers (hg : Generated g) (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    {r : ℂ} (w : ∀ j : ℕ, Wave x y 2 (j • s) (r^j))
    (cover : ∀ n, Orders x g n → n ∣ orderOf (s g)) :
    ∃ a : G, y = fun u => x (a+u) := by
  haveI : NeZero (orderOf (s g)) := ⟨(root_order s g).ne'⟩
  have h : IsPrimitiveRoot (s g) (orderOf (s g)) := IsPrimitiveRoot.iff_orderOf.mpr rfl
  have e := w (orderOf (s g))
  rw [period hg s] at e
  obtain ⟨j,_,hj⟩ := h.eq_pow_of_pow_eq_one (e.closed eq (by decide))
  refine translate (AddChar.doubleDualEmb (j • g)) (fun t i => ?_)
  change _ = t (j • g) * _
  by_cases nz : coeff x t i ≠ 0
  · obtain ⟨b,rfl⟩ := multiple hg (cover _ ⟨t,i,nz,rfl⟩)
    rw [AddChar.nsmul_apply,s.map_nsmul_eq_pow,hj]
    exact phase hx eq nz (w b)
  have u := pair_identity eq (by decide) t i
  rw [not_ne_iff] at nz
  rw [nz,zero_mul] at u
  rw [nz,mul_zero]
  by_contra z
  exact mul_ne_zero z (hy.neg _ _ z) u.symm

theorem dyadic_align (hg : Generated g) (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    {i l : I} (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0)
    (dy : orderOf (s g) = 2^a) (cover : ∀ n, Orders x g n → n ∣ orderOf (s g)) :
    ∃ b : G, y = fun u => x (b+u) :=
  from_powers hg hx hy eq (dyadic_waves hx eq ns n2 (dy ▸ period hg s : (2^a : ℕ) • s = 0)) cover

assert_kernel_only dyadic_align

end
end TetraStereo.Four.Law.Spectral.Binary
