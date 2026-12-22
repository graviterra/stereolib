import TetraStereo.Combinatorics.FourLawRingBand

/-! A third-turn period transfers to a quarter-turn period. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool} {g : Steps p}

def sig (f : Steps p → ℂ) (s : AddChar (Steps p) ℂ) := ∑ d, s d * f d

theorem shift (f : Steps p → ℂ) (a : Steps p) (s : AddChar (Steps p) ℂ) :
    sig (fun d => f (a+d)) s = s (-a) * sig f s :=
  coeff_translate (fun d (_ : Unit) => f d) s () a

theorem period {f : Steps p → ℂ} {a : Steps p} {s : AddChar (Steps p) ℂ}
    (h : ∀ d, f (a+d) = f d) (l : sig f s ≠ 0) : s a = 1 := by
  have e := shift f a s
  simp only [h] at e
  have t : s (-a) = 1 := mul_right_cancel₀ l (e.symm.trans (one_mul _).symm)
  simpa [s.map_add_eq_mul,t] using (s.map_add_eq_mul (-a) a).symm

theorem turns (hg : Binary.Generated g) {f : Steps p → ℂ} {a : Steps p}
    (h : ∀ n, sig f (mode p n) ≠ 0 → mode p n a = 1) (d : Steps p) :
    f (a+d) = f d := by
  suffices (fun d (_ : Unit) => f (a+d)) = (fun d _ => f d) from
    congrFun (congrFun this d) ()
  apply separate
  intro s _
  have u : orderOf (s g) ∣ orderOf (mode p 1 g) := by
    rw [mode_order g hg, Nat.gcd_one_right, Nat.div_one, ← generator_order g hg,
      orderOf_dvd_iff_pow_eq_one,← s.map_nsmul_eq_pow]
    have z : orderOf g.toMul • g = 0 :=
      Additive.toMul.injective (by rw [toMul_nsmul,pow_orderOf_eq_one]; rfl)
    rw [z,AddChar.map_zero_eq_one]
  obtain ⟨n,e⟩ := Binary.multiple hg u
  rw [mode,one_smul] at e
  change mode p n = s at e
  subst s
  change sig _ _ = sig f _
  rw [shift]
  by_cases nz : sig f (mode p n) = 0
  · rw [nz,mul_zero]
  have t := (mode p n).map_add_eq_mul (-a) a
  rw [neg_add_cancel,AddChar.map_zero_eq_one,h n nz,mul_one] at t
  rw [← t,one_mul]

theorem paired {a : Steps p} (ord : orderOf a.toMul = 4) {n : ℕ} (h : n%4=2) :
    mode p n a = -1 := by
  have bad : mode p n a ≠ 1 := by
    rw [Ne,mode_trivial,← orderOf_dvd_iff_pow_eq_one,ord]; omega
  have e : mode p n a * mode p n a = 1 := by
    rw [← AddChar.add_apply,← mode_add,mode_trivial,← orderOf_dvd_iff_pow_eq_one,ord]
    omega
  exact (sq_eq_one_iff.mp (by rw [sq]; exact e : mode p n a ^ 2 = 1)).resolve_left bad

theorem plate (hp : Odd p) (hg : Binary.Generated g)
    (dvd : 12 ∣ p-1) (two : pairFourier (ones v) 2 ≠ 0) (q : Quiet v)
    {a b : Steps p} (ha : orderOf a.toMul = 3) (hb : orderOf b.toMul = 4)
    (i : ZMod p) (d : Steps p) :
    profile v (a+d) i + profile v (b+(a+d)) i =
    profile v d i + profile v (b+d) i := by
  let f := fun d => profile v d i
  apply turns (f := fun d => f d + f (b+d)) hg _ d
  intro n ns
  by_cases z : n%12 = 0
  · rw [mode_trivial,← orderOf_dvd_iff_pow_eq_one,ha];omega
  have eq : (1 + mode p n (-b)) * coeff (profile v) (mode p n) i ≠ 0 := by
    rw [add_mul,one_mul]
    change sig f _ + _ * sig f _ ≠ 0
    rw [← shift]
    simpa only [sig,mul_add,sum_add_distrib] using ns
  have nz := right_ne_zero_of_mul eq
  have cases := band hp dvd two q nz
  have neg := paired (n:=n) hb (by omega)
  have inv := (mode p n).map_add_eq_mul (-b) b
  rw [neg_add_cancel,AddChar.map_zero_eq_one,neg,mul_neg_one] at inv
  exact (left_ne_zero_of_mul eq (by linear_combination inv)).elim

def Only (v : ZMod p → Bool) (k : ℕ) (f : Steps p → ℂ) : Prop :=
  ∀ s, sig f s ≠ 0 → Seen v k s

theorem transfer (hg : Binary.Generated g)
    {a b : Steps p} (ha : orderOf a.toMul = 3) (hb : orderOf b.toMul = 4)
    (q : Quiet v) {f : Steps p → ℂ} (hf : Only v 3 f)
    (odd : ∀ n, Odd n → 3 ∣ n → ¬ Live v (mode p n))
    (inv : ∀ d, f (a+d) = f d) (d : Steps p) :
    f (b+d) = f d := by
  apply turns hg _ d
  intro n nz
  have h := period inv nz
  rw [mode_trivial,← orderOf_dvd_iff_pow_eq_one,ha] at h
  have l := hf _ nz
  have e : ¬ Odd n := fun o => odd n o h l
  rw [Nat.odd_iff] at e
  have miss : n%12 ≠ 6 := by
    obtain ⟨i,hi⟩ := l
    exact fun he => silent q he ⟨⟨i.val, i.property.trans (by decide)⟩,hi⟩
  rw [mode_trivial,← orderOf_dvd_iff_pow_eq_one,hb]
  omega

assert_kernel_only transfer
assert_kernel_only plate
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
