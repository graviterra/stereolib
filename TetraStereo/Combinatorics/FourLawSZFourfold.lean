import TetraStereo.Combinatorics.FourLawZFamily
import TetraStereo.Combinatorics.FourLawYSixteen
/-! Four-factor versions of the dyadic, stride, and simultaneous-shift lemmas.
Adapted from FourLawYDyadic, YStride, YBridge and YCommon. -/

namespace TetraStereo.Four.Law.Spectral.Split
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}
namespace Fourfold
theorem along (hx : Rational x) (eq : Deck 4 x y) (i : I)
    (live : ∀ j : ℕ, coeff x (t + j • s) i ≠ 0) : ∃ c, Powers x y s c := by
  let r (j : ℕ) := ratio x y (t + j • s) i
  let b := ratio x y (-t) i
  have base (j : ℕ) : Wave x y 1 (t + j • s) (r j) := Wave.base i (live j)
  have zero : coeff x t i ≠ 0 := by simpa using live 0
  have back : Wave x y 1 (-t) b := Wave.base i (hx.neg _ _ zero)
  have step (j : ℕ) : Wave x y 2 (j • s) (r j*b) := by
    have e := (base j).mul back
    rwa [show t+j • s+-t = j • s by abel] at e
  have one := step 1
  rw [one_smul] at one
  refine ⟨r 1*b,fun j => ?_⟩
  have ident : (r 1*b)^j = r j*b := by
    induction j with
    | zero =>
      have h := step 0
      rw [zero_nsmul] at h
      rw [pow_zero,h.closed eq (by decide)]
    | succ j ih =>
      have w := (base j).mul one
      rw [add_assoc,← succ_nsmul] at w
      have f := w.compare (base (j+1)) (Wave.base i (hx.neg _ _ (live (j+1)))) eq
        (by decide) (by decide)
      rw [pow_succ,ih,mul_right_comm,f]
  rw [ident]
  exact step j

theorem dyadic [IsAddCyclic G] (card : Fintype.card G = 2^a*m) (odd : Odd m)
    (z : G) (hz : z+z = 0) (ht : t z = -1) (hs : s z = 1)
    (hx : Rational x) (eq : Deck 4 x y) (i : I) (live : coeff x t i ≠ 0) :
    ∃ c, Powers x y (m • s) c := by
  apply along (t := t) hx eq i
  intro j
  obtain ⟨u,hu,e⟩ := shift (s := j • s) card odd z hz ht
    (by rw [AddChar.nsmul_apply,hs,one_pow])
  rw [smul_comm j m,← e]
  exact hx.unit _ _ hu live

assert_kernel_only along
assert_kernel_only dyadic

theorem advance (hx : Rational x) (eq : Deck 4 x y)
    (i : I) (h : coeff x s i ≠ 0) {j δ r : ℕ} {c : ℂ}
    (step : Wave x y 2 ((δ*r) • s) (c ^ δ))
    (ih : Wave x y 2 ((j*r) • s) (c ^ j))
    (units : ∃ u v : ℕ, u.Coprime (Fintype.card G) ∧ v.Coprime (Fintype.card G) ∧
        (u+δ*r).Coprime (Fintype.card G) ∧ u+v ≡ j*r [MOD Fintype.card G]) :
    Wave x y 2 (((j+δ)*r) • s) (c ^ (j+δ)) := by
  obtain ⟨u,v,hu,hv,hu',hj⟩ := units
  have nu := hx.unit s i hu h
  have nv := hx.unit s i hv h
  have nu' := hx.unit s i hu' h
  have f : u • s + v • s = (j*r) • s := by
    rw [← add_smul]
    ext a
    simp only [AddChar.nsmul_apply,← s.map_nsmul_eq_pow]
    exact congrArg s (nsmul_eq_nsmul_iff_modEq.mpr (hj.of_dvd addOrderOf_dvd_card))
  have a := Wave.base (y := y) i nu
  have b := Wave.base (y := y) i nv
  have a' := Wave.base (y := y) i nu'
  obtain ⟨_,bw⟩ := Wave.inverse_pair (y := y) hx _ _ i nu nv
  rw [← f] at ih
  have e1 := ih.compare (a.mul b) bw eq (by decide) (by decide)
  have ab := a.mul step
  rw [← add_smul] at ab
  have e2 := ab.compare a' (Wave.base i (hx.neg _ _ nu')) eq (by decide) (by decide)
  have out := a'.mul b
  rw [← add_smul,add_right_comm,add_smul (u+v),add_smul u v,f,← add_smul] at out
  rw [add_mul,pow_add,e1,mul_right_comm, e2]
  exact out


private theorem small {J : Type} (eq : Deck 4 x y)
    (S : J → AddChar G ℂ) (c : J → ℂ) (hn : ∀ j, Powers x y (S j) (c j))
    (T : Finset J) (ht : T.card ≤ 1+1) :
    ∃ a : G, ∀ j ∈ T, S j a = c j := by
  classical
  have e := ((Probe.product T (fun j _ =>
    powered_hit eq (by decide : 2 ≤ 4) _ _ (hn j))).raise (by omega : 2*T.card ≤ 4)).total eq
  have h : (∑ a, ∏ j ∈ T, hit (S j) 1 a) =
      ∑ a, ∏ j ∈ T, hit (S j) (c j) a := by exact_mod_cast e
  have pos : 0 < ∑ a, ∏ j ∈ T, hit (S j) 1 a := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun a => ∏ j ∈ T, hit (S j) 1 a)
      (fun _ _ => Nat.zero_le _) (mem_univ (0:G)))
    simp [hit]; exact pow_pos Fintype.card_pos _
  rw [h] at pos
  by_contra! bad
  refine pos.ne' (sum_eq_zero fun a _ => ?_)
  obtain ⟨j,hj,hne⟩ := bad a
  exact prod_eq_zero hj (by simp [hit,hne])


/-- One translation realizes all the quadratic projectors at once. -/
theorem common_shift [IsAddCyclic G] (eq : Deck 4 x y) :
    ∃ a : G, ∀ s : AddChar G ℂ, ∀ c : ℂ, Powers x y s c → s a = c := by
  let J := {u : AddChar G ℂ × ℂ // Powers x y u.1 u.2}
  let S := fun j : J => j.val.1
  let c := fun j : J => j.val.2
  have all : ∃ a : G, ∀ j : J, S j a = c j := by
    by_contra! bad
    choose j hj using bad
    obtain ⟨a,ha⟩ := helly additive_cyclic S c (small eq S c (fun j => j.property)) (univ.image j)
    exact hj a (ha _ (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨a,ha⟩ := all
  exact ⟨a,fun s c h => ha ⟨(s,c),h⟩⟩

theorem bridge (card : Fintype.card G = 2^a*m) (odd : Odd m)
    (hx : Rational x) (eq : Deck 4 x y) (i : I) (h : coeff x s i ≠ 0)
    {c : ℂ} (pw : Powers x y (m • s) c)
    (start : Wave x y 2 ((m+1) • s) (c * ratio x y s i)) :
    Powers x y ((m+1) • s) (c*ratio x y s i) := by
  let d := ratio x y s i
  have b := Wave.base (y := y) i h
  have first : Wave x y 2 ((1*(m+1)) • s) ((c*d)^1) := by
    rw [one_mul,pow_one]
    exact start
  have second : Wave x y 2 ((2*(m+1)) • s) ((c*d)^2) := by
    have co : (2*m+1).Coprime (Fintype.card G) := by
      rw [card,Nat.coprime_mul_iff_right]
      refine ⟨Nat.prime_two.coprime_pow_of_not_dvd (by omega),?_⟩
      rw [add_comm,Nat.coprime_add_mul_right_left];simp
    have nz := hx.unit s i co h
    have w := (pw 2).mul b
    rw [← mul_smul,← succ_nsmul] at w
    have f := Wave.base (y := y) i nz
    have e := w.compare f (Wave.base i (hx.neg _ _ nz)) eq (by decide) (by decide)
    have out := f.mul b
    rw [← succ_nsmul,← e,show 2*m+1+1=2*(m+1) by omega] at out
    rw [mul_pow,pow_two d,← mul_assoc]
    exact out
  intro j
  rw [← mul_smul]
  change Wave x y 2 _ ((c*d)^j)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [zero_mul,zero_nsmul,pow_zero]; exact Wave.identity
    | succ j =>
      by_cases e : j%3 = 1
      · have w := advance hx eq i h second (ih (j-1) (by omega))
          (by rw [card];exact units _ odd _ _ (.inr rfl) (.inr ⟨rfl,by omega⟩))
        rwa [show j-1+2 = j+1 by omega] at w
      exact advance hx eq i h first (ih j (by omega))
        (by rw [card];exact units _ odd _ _ (.inl rfl) (.inl ⟨rfl,e⟩))

assert_kernel_only bridge
assert_kernel_only common_shift
assert_kernel_only advance
end Fourfold
end
end TetraStereo.Four.Law.Spectral.Split
