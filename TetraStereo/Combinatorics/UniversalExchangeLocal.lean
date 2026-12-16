import TetraStereo.Combinatorics.UniversalExchangePeriod
import Mathlib.NumberTheory.FrobeniusNumber

/-! # Exactly what is lost if each prime gets a different witness? -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange
open Nat

/-- Test k after allowing a different multiplier prime to p at each p. -/
def LocalPass (s : Set ℕ) (k : ℕ) := ∀ p : ℕ, p.Prime → ∃ a, ¬ p ∣ a ∧ k*a ∈ s

/-- Any nonempty union of sets of multiples passes these tests precisely on the
multiples of its gcd. Even an infinite union is allowed. -/
theorem local_gcd (s : Set ℕ) (ne : s.Nonempty)
    (up : ∀ {u v}, u ∈ s → u ∣ v → v ∈ s) (k : ℕ) :
    LocalPass s k ↔ setGcd s ∣ k := by
  constructor
  · intro h
    apply (dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p j hp hb
    obtain ⟨a,ha,hs⟩ := h p hp
    exact ((hp.coprime_iff_not_dvd.mpr ha).pow_left j).dvd_of_dvd_mul_right
      (hb.trans (setGcd_dvd_of_mem hs))
  intro h p hp
  by_cases hk : k = 0
  · obtain ⟨u,hu⟩ := ne
    exact ⟨1,hp.not_dvd_one,up hu (by simp [hk])⟩
  have b : ¬ p ^ (k.factorization p + 1) ∣ setGcd s := by
    intro w
    exact (Nat.lt_succ_self _).not_ge ((hp.pow_dvd_iff_le_factorization hk).mp (w.trans h))
  rw [dvd_setGcd_iff] at b
  push Not at b
  obtain ⟨u,hu,a⟩ := b
  have u0 : u ≠ 0 := by rintro rfl; exact a (dvd_zero _)
  have le : u.factorization p ≤ k.factorization p :=
    Nat.le_of_not_gt fun e => a ((hp.pow_dvd_iff_le_factorization u0).mpr e)
  refine ⟨ordCompl[p] u,not_dvd_ordCompl hp u0,up hu ?_⟩
  have z := Nat.mul_dvd_mul ((hp.pow_dvd_iff_le_factorization hk).mpr le) (dvd_refl (ordCompl[p] u))
  rwa [ordProj_mul_ordCompl_eq_self] at z

theorem local_span (s : Set ℕ) (ne : s.Nonempty)
    (up : ∀ {u v}, u ∈ s → u ∣ v → v ∈ s) (k : ℕ) :
    LocalPass s k ↔ (k : ℤ) ∈ Ideal.span (((↑) : ℕ → ℤ) '' s) := by
  rw [local_gcd s ne up,← Nat.span_singleton_setGcd,Ideal.mem_span_singleton,Int.natCast_dvd,Int.natAbs_natCast]

variable {I : Type} (m : Marking I) (D : Set (XYZ I → ℝ)) (g : Op I)

def possible : Set ℕ := {k | ∃ x, Moves m D x (g ^ k)}

theorem possible_up {u v : ℕ} (h : u ∈ possible m D g) (a : u ∣ v) :
    v ∈ possible m D g := by
  obtain ⟨x,b⟩ := h
  obtain ⟨j,rfl⟩ := a
  refine ⟨x,?_⟩
  rw [pow_mul]
  exact (dynamic m D x b.2.source_mem).pow_mem b _

theorem possible_nonempty (h : D.Nonempty) : (possible m D g).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨0,x,by rw [pow_zero]; exact Moves.one m hx⟩

theorem mixed_iff (h : D.Nonempty) (k : ℕ) :
    (∀ p : ℕ, p.Prime → ∃ a : ℕ, ¬ p ∣ a ∧ ∃ x, Moves m D x ((g ^ k) ^ a)) ↔
      setGcd (possible m D g) ∣ k := by
  rw [← local_gcd _ (possible_nonempty m D g h) (possible_up m D g)]
  simp only [LocalPass,possible,Set.mem_setOf,pow_mul]

/-- Exactness at every exponent is equivalent to one component realizing
all powers seen anywhere. The gcd itself is a single decisive test. -/
theorem common_iff (h : D.Nonempty) :
    (∀ k, LocalPass (possible m D g) k → k ∈ possible m D g) ↔
      ∃ x ∈ D, ∀ k : ℕ, k ∈ possible m D g ↔ Moves m D x (g ^ k) := by
  have e := local_gcd _ (possible_nonempty m D g h) (possible_up m D g)
  constructor
  · intro all
    obtain ⟨x,b⟩ := all _ ((e _).mpr dvd_rfl)
    refine ⟨x,b.2.source_mem,fun k => ⟨fun a => ?_,fun z => ⟨x,z⟩⟩⟩
    obtain ⟨j,rfl⟩ := setGcd_dvd_of_mem a
    rw [pow_mul]
    exact (dynamic m D x b.2.source_mem).pow_mem b _
  rintro ⟨x,hx,one⟩ k a
  apply (one k).mpr
  apply (moves_local m hx _).mpr
  intro p hp
  obtain ⟨j,b,c⟩ := a p hp
  exact ⟨j,b,by rw [← pow_mul]; exact (one _).mp c⟩

theorem first_failure (h : D.Nonempty)
    (bad : ∃ k, LocalPass (possible m D g) k ∧ k ∉ possible m D g) :
    let d := setGcd (possible m D g)
    0 < d ∧ LocalPass (possible m D g) d ∧ d ∉ possible m D g ∧
      ∀ k, LocalPass (possible m D g) k → k ∉ possible m D g → d ≤ k := by
  have e := local_gcd _ (possible_nonempty m D g h) (possible_up m D g)
  have z : 0 ∈ possible m D g := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,by rw [pow_zero]; exact Moves.one m hx⟩
  obtain ⟨k,l,b⟩ := bad
  have nd : setGcd (possible m D g) ∉ possible m D g :=
    fun a => b (possible_up m D g a ((e _).mp l))
  exact ⟨Nat.pos_of_ne_zero (fun eq => nd (eq.symm ▸ z)),(e _).mpr dvd_rfl,nd,
    fun i w t => Nat.le_of_dvd (Nat.pos_of_ne_zero fun eq => t (eq.symm ▸ z)) ((e i).mp w)⟩

assert_kernel_only local_gcd
assert_kernel_only local_span
assert_kernel_only possible_up
assert_kernel_only possible_nonempty
assert_kernel_only mixed_iff
assert_kernel_only common_iff
assert_kernel_only first_failure
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange
