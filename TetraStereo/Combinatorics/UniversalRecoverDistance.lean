import TetraStereo.Combinatorics.UniversalRecoverDistanceSharp

/-!
# Reading the latent prime period of a 210-site binary ring

The guarantees concern period identification. Within a given period the
underlying word may be ambiguous even when the period is determined.
-/
namespace TetraStereo.Combinatorics.Universal.Recover

variable {p q n : ℕ} {x y z : ℕ → Bool}

/-- An ideal nonconstant block on a ring with n labeled sites. -/
def PrimeWord (n p : ℕ) (x : ℕ → Bool) := p.Prime ∧ p ∣ n ∧ Word p x

/-- A report lies in the error balls of two different latent periods. -/
def Ambiguous (n e f : ℕ) :=
  ∃ p q x y z, p ≠ q ∧ PrimeWord n p x ∧ PrimeWord n q y ∧
    mismatch n x z ≤ e ∧ mismatch n y z ≤ f

theorem ambiguous_iff (n e f : ℕ) :
    Ambiguous n e f ↔ ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧
      gap n p q ≤ e+f := by
  constructor
  · rintro ⟨p,q,x,y,z,ne,⟨hp,pn,hx⟩,⟨hq,qn,hy⟩,a,b⟩
    exact ⟨p,q,ne,hp,hq,pn,qn,(ambiguity_iff ((Nat.coprime_primes hp hq).mpr ne)
      pn qn hp.two_le hq.two_le e f).mp ⟨x,y,z,hx,hy,a,b⟩⟩
  rintro ⟨p,q,ne,hp,hq,pn,qn,h⟩
  obtain ⟨x,y,z,hx,hy,a,b⟩ := (ambiguity_iff ((Nat.coprime_primes hp hq).mpr ne)
    pn qn hp.two_le hq.two_le e f).mpr h
  exact ⟨p,q,x,y,z,ne,⟨hp,pn,hx⟩,⟨hq,qn,hy⟩,a,b⟩

theorem gap_table_210 :
    gap 210 2 3 = 105 ∧ gap 210 2 5 = 105 ∧ gap 210 2 7 = 105 ∧
    gap 210 3 5 = 84 ∧ gap 210 3 7 = 80 ∧ gap 210 5 7 = 60 := by decide

theorem prime_210 (hp : p.Prime) (pn : p ∣ 210) : p ∈ ([2,3,5,7] : List ℕ) := by
  rw [show 210 = 2*(3*(5*7)) by decide,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)] at pn
  simpa using pn

theorem gap_bound_210 (hp : p.Prime) (hq : q.Prime) (pn : p ∣ 210) (qn : q ∣ 210)
    (ne : p ≠ q) : 60 ≤ gap 210 p q := by
  have e : ∀ i ∈ ([2,3,5,7] : List ℕ), ∀ j ∈ ([2,3,5,7] : List ℕ),
      i ≠ j → 60 ≤ gap 210 i j := by decide
  exact e _ (prime_210 hp pn) _ (prime_210 hq qn) ne

theorem separated_210 (hp : p.Prime) (hq : q.Prime) (pn : p ∣ 210) (qn : q ∣ 210)
    (ne : p ≠ q) (hx : Word p x) (hy : Word q y) :
    60 ≤ mismatch 210 x y :=
  (gap_bound_210 hp hq pn qn ne).trans
    (lower_gap ((Nat.coprime_primes hp hq).mpr ne) pn qn hx hy)

theorem least_210 :
    IsLeast {d : ℕ | ∃ p q x y, p ≠ q ∧ PrimeWord 210 p x ∧ PrimeWord 210 q y ∧
      mismatch 210 x y = d} 60 := by
  refine ⟨⟨5,7,pulse 5,pulse 7,by decide,⟨by decide,by decide,word_pulse (by decide)⟩,
    ⟨by decide,by decide,word_pulse (by decide)⟩,?_⟩,?_⟩
  · exact (pulse_gap (by decide : Nat.Coprime 5 7) (by decide : 5 ∣ 210)
      (by decide) (by decide) (by decide)).trans (by decide)
  rintro _ ⟨p,q,x,y,ne,⟨hp,pn,hx⟩,⟨hq,qn,hy⟩,rfl⟩
  exact separated_210 hp hq pn qn ne hx hy

theorem ambiguous_210 (e f : ℕ) : Ambiguous 210 e f ↔ 60 ≤ e+f := by
  rw [ambiguous_iff]
  constructor
  · rintro ⟨p,q,ne,hp,hq,pn,qn,h⟩
    exact (gap_bound_210 hp hq pn qn ne).trans h
  intro h
  exact ⟨5,7,by decide,by decide,by decide,by decide,by decide,h⟩

theorem recover_210 (hx : PrimeWord 210 p x) (hy : PrimeWord 210 q y)
    (a : mismatch 210 x z ≤ 29) (b : mismatch 210 y z ≤ 29) : p = q := by
  by_contra ne
  have bad := (ambiguous_210 29 29).mp ⟨p,q,x,y,z,ne,hx,hy,a,b⟩
  omega

theorem threshold_210 (e : ℕ) : ¬ Ambiguous 210 e e ↔ e ≤ 29 := by
  rw [ambiguous_210]
  omega

assert_kernel_only ambiguous_iff
assert_kernel_only gap_table_210
assert_kernel_only prime_210
assert_kernel_only gap_bound_210
assert_kernel_only separated_210
assert_kernel_only least_210
assert_kernel_only ambiguous_210
assert_kernel_only recover_210
assert_kernel_only threshold_210
end TetraStereo.Combinatorics.Universal.Recover
