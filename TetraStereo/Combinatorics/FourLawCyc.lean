import TetraStereo.Combinatorics.FourLawCycSamples

/-! Two active Fourier orders determine a binary cyclic list from its three-deck. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {n : ℕ} {i : I}

variable {g : G}

omit [AddCommGroup G] [Fintype G] in
theorem binary_rational (h : ∀ a i, x a i = 0 ∨ x a i = 1) : Rational x := by
  intro a j
  rcases h a j with h|h
  · exact ⟨0,by simpa using h⟩
  exact ⟨1,by simpa using h⟩

private theorem inactive (hy : Rational y) (eq : Deck 3 x y) (h : coeff x t i = 0) :
    coeff y t i = 0 := by
  by_contra nz
  have e := pair_identity eq (by decide) t i
  rw [h,zero_mul] at e
  exact mul_ne_zero nz (hy.neg _ _ nz) e.symm

theorem torsion_first (hs : IsPrimitiveRoot (s g) n) (hn : 0 < n) (even : 2 ∣ n)
    (kill : n • s = 0)
    (span : ∀ t : AddChar G ℂ, ∀ j, coeff x t j ≠ 0 → ∃ k : ℕ, t = k • s)
    (bx : ∀ a i, x a i = 0 ∨ x a i = 1) (by' : ∀ a i, y a i = 0 ∨ y a i = 1)
    (eq : Deck 3 x y) (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) i ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ratio x y s i ^ k = 1 := by
  have hx := binary_rational bx
  have hy := binary_rational by'
  by_contra bad
  have d : 6 ∣ n := by
    have three : 3 ∣ n := by
      by_contra nt
      have nv := survives hx hn kill ns (Nat.prime_three.coprime_iff_not_dvd.mpr nt)
      exact bad (odd_extra hx eq ns n2 (by decide) (dvd_refl 3) nv hn kill)
    omega
  obtain ⟨c,z,hc,hz,base,units⟩ := unit_values hx hy eq hn d kill ns n2
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j,_,hj⟩ := hs.eq_pow_of_pow_eq_one hc
  let a := j • g
  let q := (n/6) • g
  have sa : s a = c := by rw [show a = j • g from rfl,s.map_nsmul_eq_pow,hj]
  have hw : IsPrimitiveRoot (s q) 6 := by
    rw [show q = (n/6) • g from rfl,s.map_nsmul_eq_pow]
    exact hs.pow hn (by rw [mul_comm,Nat.mul_div_cancel' d])
  have modes (t : AddChar G ℂ) :
      ∃ e : ℕ, e ≤ 4 ∧ (coeff x t i ≠ 0 → s q ^ 2 * t q = s q ^ e) ∧
        z^2 * coeff y t i = z^e * t a * coeff x t i := by
    by_cases live : coeff x t i = 0
    · exact ⟨0,by decide,fun h => (h live).elim,by rw [inactive hy eq live,live,mul_zero,mul_zero]⟩
    obtain ⟨k,rfl⟩ := span t i live
    obtain ⟨e,he,r,ph⟩ := support hx eq hn d kill ns n2 hc hz units bad k live
    refine ⟨e,he,fun _ => ?_,?_⟩
    · rw [AddChar.nsmul_apply,← pow_add,add_comm 2,power hw.pow_eq_one r]
    rw [AddChar.nsmul_apply,sa,← ph,mul_assoc,ratio,div_mul_cancel₀ _ live]
  choose e he sw sz using modes
  have root := rotations (fun b => bx b i) (fun b => by' b i) ns rfl hw hz he sw sz
  apply bad
  refine ⟨n,hn,?_⟩
  rw [base,mul_pow,hc,mul_one]
  exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr root) d)

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic

namespace TetraStereo.Four.Law.Spectral.Binary
open Cyclic
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {g : G} {s : AddChar G ℂ} {n : ℕ}

/-- Two active orders on the cyclic quotient suffice for one common shift.
A list may be repeated on a larger group. The span hypothesis says that
all its active modes factor through the chosen quotient. -/
theorem two_orders (hg : Generated g) (hs : IsPrimitiveRoot (s g) n) (hn : 0 < n)
    (even : 2 ∣ n)
    (span : ∀ t : AddChar G ℂ, ∀ j, coeff x t j ≠ 0 → ∃ k : ℕ, t = k • s)
    (bx : ∀ a i, x a i = 0 ∨ x a i = 1) (by' : ∀ a i, y a i = 0 ∨ y a i = 1)
    (eq : Deck 3 x y) {i : I} (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) i ≠ 0) :
    ∃ a : G, y = fun u => x (a+u) := by
  have kill := period hg s
  rw [IsPrimitiveRoot.iff_orderOf.mp hs] at kill
  have tor := torsion_first hs hn even kill span bx by' eq ns n2
  have hx := binary_rational bx
  have hy := binary_rational by'
  have waves := even_powers hx hy eq ns n2 hn even kill tor
  have root : ratio x y s i ^ n = 1 := by
    have v := waves n
    rw [kill] at v
    exact v.closed eq (by decide)
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j,_,hj⟩ := hs.eq_pow_of_pow_eq_one root
  refine translate (AddChar.doubleDualEmb (j • g)) (fun t l => ?_)
  by_cases h : coeff x t l = 0
  · rw [inactive hy eq h,h,mul_zero]
  obtain ⟨k,rfl⟩ := span t l h
  change _ = (k • s) (j • g) * _
  rw [AddChar.nsmul_apply,s.map_nsmul_eq_pow,hj]
  exact phase hx eq h (waves k)

assert_kernel_only Cyclic.torsion_first
assert_kernel_only two_orders
#print axioms two_orders

end
end TetraStereo.Four.Law.Spectral.Binary
