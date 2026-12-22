import TetraStereo.Gaussian.ProbeLayers

/-!
# Graviterra — finite separation upper bound for every probe

For injected images under endomorphisms differing by a multiple of
2^k, the symmetric distance is at most 1-k/N at depth N. This holds
for every subgroup of a finite abelian group killed by 2^N. The
uncorrected comparison into the quotient has both domain and codomain
length bounds. A single application of dyadic contraction then suffices.
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage

open Hat Function Layers

variable {E : Type} [AddCommGroup E] (P Q : AddSubgroup E)
  {A B C : AddMonoid.End E} {k N : ℕ}

def gap : ℝ := size E P + size E Q - 2 * size E ↥(P ⊓ Q)

lemma map_size (h : Injective A) : size E (P.map A) = size E P := by
  let f : P → P.map A := fun x => ⟨A x,x,x.property,rfl⟩
  apply Eq.symm
  apply size_congr E
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · exact fun _ _ e => Subtype.ext (h (congrArg Subtype.val e))
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

lemma comparison (h : ∀ x, A x = B x + (2^k : ℕ) • C x) :
    (cosets (P.map A) (P.map B)).range =
      (times (((QuotientAddGroup.mk' (P.map B)).comp C).comp P.subtype) k).range := by
  let q := QuotientAddGroup.mk' (P.map B)
  have e (x : P) : q (A x) = (2^k : ℕ) • q (C x) := by
    have hz : q (B x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,x.property,rfl⟩
    rw [h,map_add,hz,zero_add,map_nsmul]
  ext y
  constructor
  · rintro ⟨⟨_,x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x,hx⟩,(e ⟨x,hx⟩).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨⟨_,x,x.property,rfl⟩,e x⟩

variable [Finite E] [Nontrivial E]

lemma quotient_length :
    size E (E ⧸ P) + size E P = 1 := by
  rw [← size_prod,← size_self E]
  unfold size
  rw [Nat.card_prod,← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup P]

theorem upper (hN : 0 < N) (kN : k ≤ N) (killed : ∀ x : E, (2^N : ℕ) • x = 0)
    (ha : Injective A) (hb : Injective B) (h : ∀ x, A x = B x + (2^k : ℕ) • C x) :
    gap (P.map A) (P.map B) ≤ 1 - (k:ℝ)/N := by
  let R := ((QuotientAddGroup.mk' (P.map B)).comp C).comp P.subtype
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h₁ : size E R.range ≤ size E P := by
    rw [size_map E R]
    exact le_add_of_nonneg_right (size_nonneg _ _)
  have h₂ : size E R.range + size E P ≤ 1 := by
    have q := quotient_length (P.map B)
    rw [map_size P hb] at q
    exact (add_le_add_left (size_sub E R.range) _).trans_eq q
  have hh : 2 * size E R.range ≤ 1 := by linarith only [h₁,h₂]
  have hz (x : P) : (2^N : ℕ) • R x = 0 := by
    rw [← map_nsmul R,show (2^N : ℕ) • x = 0 from Subtype.ext (killed x),map_zero]
  have b := contraction E R hz kN
  have g := size_cosets E (P.map A) (P.map B)
  rw [comparison P h] at g
  have e : gap (P.map A) (P.map B) = 2 * size E (times R k).range := by
    unfold gap
    unfold R
    rw [g,map_size P ha,map_size P hb]
    ring
  rw [e]
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hn.ne']
  linarith only [b,mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (N:ℝ) - k from sub_nonneg.mpr (Nat.cast_le.mpr kN))]

#print axioms map_size
#print axioms comparison
#print axioms quotient_length
#print axioms upper

end Graviterra.Probe.FiniteStage
