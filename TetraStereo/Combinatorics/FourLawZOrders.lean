import TetraStereo.Combinatorics.FourLawZPowers

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

def Generated (g : G) := ∀ a : G, ∃ j : ℕ, j • g = a

theorem generator [IsAddCyclic G] : ∃ g : G, Generated g := by
  let e := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)
  haveI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  refine ⟨e 1,fun a => ⟨(e.symm a).val,?_⟩⟩
  rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,e.apply_symm_apply]

variable {g : G}

omit [Fintype G] in
theorem period (hg : Generated g) (s : AddChar G ℂ) : orderOf (s g) • s = 0 := by
  ext a
  obtain ⟨b,rfl⟩ := hg a
  rw [AddChar.nsmul_apply,AddChar.map_nsmul_eq_pow,pow_right_comm,pow_orderOf_eq_one]
  simp

theorem multiple (hg : Generated g) (d : orderOf (t g) ∣ orderOf (s g)) :
    ∃ j : ℕ, j • s = t := by
  haveI : NeZero (orderOf (s g)) := ⟨(root_order s g).ne'⟩
  have h : IsPrimitiveRoot (s g) (orderOf (s g)) := IsPrimitiveRoot.iff_orderOf.mpr rfl
  obtain ⟨j,_,hj⟩ := h.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.mp d)
  refine ⟨j,?_⟩
  ext a
  obtain ⟨b,rfl⟩ := hg a
  rw [AddChar.nsmul_apply,AddChar.map_nsmul_eq_pow,AddChar.map_nsmul_eq_pow,pow_right_comm,hj]

theorem exponent (hg : Generated g) (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    {i : I} (nz : coeff x s i ≠ 0) (odd : Odd (orderOf (s g))) :
    ∃ j : ℕ, s g ^ j = ratio x y s i := by
  haveI : NeZero (orderOf (s g)) := ⟨(root_order s g).ne'⟩
  have h : IsPrimitiveRoot (s g) (orderOf (s g)) := IsPrimitiveRoot.iff_orderOf.mpr rfl
  obtain ⟨j,_,hj⟩ := h.eq_pow_of_pow_eq_one
    (torsion hx hy eq nz (root_order s g) odd (period hg s))
  exact ⟨j,hj⟩

theorem compatible (hg : Generated g) (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    {i j : I} (ns : coeff x s i ≠ 0) (nt : coeff x t j ≠ 0) (odd : Odd (orderOf (s g)))
    {b c : ℕ} (hb : s g ^ b = ratio x y s i) (hc : t g ^ c = ratio x y t j)
    (d : orderOf (t g) ∣ orderOf (s g)) :
    b ≡ c [MOD orderOf (t g)] := by
  obtain ⟨k,hk⟩ := multiple hg d
  have w := powers hx hy eq ns (root_order s g) odd (period hg s) k
  rw [hk] at w
  have h := w.compare (Wave.base j nt) (Wave.base j (hx.neg _ _ nt)) eq (by decide) (by decide)
  rw [← hb,← hc] at h
  have hf : IsOfFinOrder (t g) := orderOf_pos_iff.mp (root_order _ _)
  apply hf.pow_eq_pow_iff_modEq.mp
  rw [← hk,AddChar.nsmul_apply,pow_right_comm (s g) k b]
  rw [← hk,AddChar.nsmul_apply] at h
  exact h

/-- The active orders may be incomparable. A common multiple, a common
divisor of the full overlap order, or coprimality suffices for compatibility. -/
def Linked (D : ℕ → Prop) : Prop :=
  ∀ b c, D b → D c → b.Coprime c ∨
    ∃ e, D e ∧ Nat.gcd b c ∣ e ∧ (b ∣ e ∨ e ∣ b) ∧ (c ∣ e ∨ e ∣ c)

def Orders (x : G → I → ℂ) (g : G) (n : ℕ) : Prop :=
  ∃ s : AddChar G ℂ, ∃ i, coeff x s i ≠ 0 ∧ orderOf (s g) = n

theorem combine {J : Type} [IsAddCyclic G] (S : J → AddChar G ℂ) (c : J → ℂ)
    (pairs : ∀ i j, ∃ u, S i u = c i ∧ S j u = c j) :
    ∃ u, ∀ i, S i u = c i := by
  have small (T : Finset J) (ht : T.card ≤ 1+1) : ∃ u, ∀ i ∈ T, S i u = c i := by
    by_cases h : T.card = 2
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp h
      obtain ⟨u,hi,hj⟩ := pairs i j
      exact ⟨u,by simp [hi,hj]⟩
    by_cases e : T.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp e
      obtain ⟨u,hi,_⟩ := pairs i i
      exact ⟨u,by simp [hi]⟩
    have he : T = ∅ := card_eq_zero.mp (by omega)
    exact ⟨0,by simp [he]⟩
  by_contra! bad
  choose j hj using bad
  obtain ⟨a,ha⟩ := helly additive_cyclic S c small (univ.image j)
  exact hj a (ha _ (mem_image_of_mem _ (mem_univ _)))

assert_kernel_only compatible
assert_kernel_only combine

end
end TetraStereo.Four.Law.Spectral.Binary
