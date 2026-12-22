import TetraStereo.Combinatorics.FourLawZOrders

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

variable {g : G}

theorem both (hg : Generated g) (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    (odd : ∀ n, Orders x g n → Odd n) (h : Linked (Orders x g))
    {i j : I} (ns : coeff x s i ≠ 0) (nt : coeff x t j ≠ 0) :
    ∃ u, s u = ratio x y s i ∧ t u = ratio x y t j := by
  have os : Orders x g (orderOf (s g)) := ⟨s,i,ns,rfl⟩
  have ot : Orders x g (orderOf (t g)) := ⟨t,j,nt,rfl⟩
  obtain ⟨b,hb⟩ := exponent hg hx hy eq ns (odd _ os)
  obtain ⟨c,hc⟩ := exponent hg hx hy eq nt (odd _ ot)
  have common : b ≡ c [MOD Nat.gcd (orderOf (s g)) (orderOf (t g))] := by
    rcases h _ _ os ot with co | ⟨e,⟨v,l,nv,rfl⟩,d,bs,ct⟩
    · rw [co]; exact Nat.modEq_one
    have ov := odd _ ⟨v,l,nv,rfl⟩
    obtain ⟨a,ha⟩ := exponent hg hx hy eq nv ov
    have left : b ≡ a [MOD Nat.gcd (orderOf (s g)) (orderOf (t g))] := by
      rcases bs with k|k
      · exact (compatible hg hx hy eq nv ns ov ha hb k).symm.of_dvd (Nat.gcd_dvd_left _ _)
      exact (compatible hg hx hy eq ns nv (odd _ os) hb ha k).of_dvd d
    apply left.trans
    rcases ct with k|k
    · exact (compatible hg hx hy eq nv nt ov ha hc k).of_dvd (Nat.gcd_dvd_right _ _)
    exact (compatible hg hx hy eq nt nv (odd _ ot) hc ha k).symm.of_dvd d
  obtain ⟨n,hn,hn'⟩ := Nat.chineseRemainder' common
  have hs := orderOf_pos_iff.mp (root_order s g)
  have ht := orderOf_pos_iff.mp (root_order t g)
  exact ⟨n • g,by rw [s.map_nsmul_eq_pow,hs.pow_eq_pow_iff_modEq.mpr hn,hb],
    by rw [t.map_nsmul_eq_pow,ht.pow_eq_pow_iff_modEq.mpr hn',hc]⟩

/-- A three-factor translation theorem for rational cyclic arrays.
Only the active orders need satisfy the parity and overlap conditions. -/
theorem align [IsAddCyclic G] (hg : Generated g)
    (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    (odd : ∀ n, Orders x g n → Odd n) (h : Linked (Orders x g)) :
    ∃ a : G, y = fun u => x (a+u) := by
  let J := {t : AddChar G ℂ × I // coeff x t.1 t.2 ≠ 0}
  let S := fun j : J => j.val.1
  let c := fun j : J => ratio x y (S j) j.val.2
  obtain ⟨a,ha⟩ := combine S c (fun j k =>
    both hg hx hy eq odd h j.property k.property)
  refine translate (AddChar.doubleDualEmb a) (fun s i => ?_)
  by_cases hn : coeff x s i ≠ 0
  · have e : s a = coeff y s i / coeff x s i := ha ⟨(s,i),hn⟩
    change _ = s a * _
    rw [e,div_mul_cancel₀ _ hn]
  have e := pair_identity eq (by decide) s i
  rw [not_ne_iff] at hn
  rw [hn,zero_mul] at e
  rw [hn,mul_zero]
  by_contra z
  exact mul_ne_zero z (hy.neg _ _ z) e.symm

theorem chain {D : ℕ → Prop} (h : ∀ b c, D b → D c → b ∣ c ∨ c ∣ b ∨ b.Coprime c) :
    Linked D := by
  intro b c hb hc
  rcases h b c hb hc with bc|cb|co
  · exact .inr ⟨b,hb,Nat.gcd_dvd_left _ _,.inl (dvd_refl _),.inr bc⟩
  · exact .inr ⟨c,hc,Nat.gcd_dvd_right _ _,.inr cb,.inl (dvd_refl _)⟩
  exact .inl co

theorem prime_power {D : ℕ → Prop} {q : ℕ} (hq : q.Prime)
    (div : ∀ n, D n → n ∣ q^m) : Linked D := by
  apply chain
  intro b c hb hc
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp (div _ hb)
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp (div _ hc)
  rcases le_total j k with u|u
  · exact .inl (pow_dvd_pow _ u)
  exact .inr (.inl (pow_dvd_pow _ u))

theorem dominant {D : ℕ → Prop} (hm : D m) (div : ∀ n, D n → n ∣ m) : Linked D := by
  intro b c hb hc
  exact .inr ⟨m,hm,dvd_trans (Nat.gcd_dvd_left _ _) (div _ hb),.inl (div _ hb),.inl (div _ hc)⟩

assert_kernel_only align
assert_kernel_only prime_power
assert_kernel_only dominant
#print axioms align

end
end TetraStereo.Four.Law.Spectral.Binary
