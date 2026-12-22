import TetraStereo.Gaussian.PrimaryKernels

/-!
# Graviterra — support survives algebraic conjugacy

The generic part is the simultaneous intersection of polynomial images.
Its rank formula needs a hypothesis on literal intersections, isolated in
`Ranked.Infima`. The finite-length support formula needs no completeness.
A conjugacy is only linear and intertwines the operators. In particular,
nothing in the argument assumes that a conjugacy preserves the rank.
-/

noncomputable section
namespace Graviterra.Primary
open Polynomial LinearMap Finset Filter Topology
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def productImage (T : Module.End K V) (f : ι → K[X]) (s : Finset ι × ℕ) :=
  LinearMap.range (aeval T (∏ p ∈ s.1, f p ^ s.2))

def freePart (T : Module.End K V) (f : ι → K[X]) :=
  ⨅ s, productImage T f s

theorem product_anti (T : Module.End K V) (f : ι → K[X]) :
    Antitone (productImage T f) := by
  intro s t h
  have hd : (∏ p ∈ s.1, f p ^ s.2) ∣ (∏ p ∈ t.1, f p ^ t.2) :=
    (prod_dvd_prod_of_dvd _ (fun i => f i ^ t.2) (fun _ _ => pow_dvd_pow _ h.2)).trans
      (prod_dvd_prod_of_subset _ _ _ h.1)
  obtain ⟨q, he⟩ := hd
  rw [productImage, productImage, he, map_mul]
  exact LinearMap.range_comp_le_range _ _

namespace Ranked
variable {T : Module.End K V} (R : Ranked T)

/-- Order continuity on literal, directed intersections in the carrier.
The indexing set runs over finite families and a common exponent. -/
structure Infima (ι : Type*) : Prop where
  meet : ∀ u : Finset ι × ℕ → Submodule K V, Antitone u →
    (∀ i, R.ok (u i)) → R.ok (⨅ i, u i)
  bound : ∀ u : Finset ι × ℕ → Submodule K V, Antitone u →
    (∀ i, R.ok (u i)) → ∀ c, (∀ i, c ≤ R.r (u i)) → c ≤ R.r (⨅ i, u i)

theorem ok_top : R.ok ⊤ := by simpa using R.kernel 0
theorem ok_bot : R.ok ⊥ := by simpa using R.kernel 1

theorem ok_product (f : ι → K[X]) (s : Finset ι × ℕ) : R.ok (productImage T f s) := by
  rw [productImage, LinearMap.range_eq_map]
  exact R.image _ R.ok_top

theorem rank_product (f : ι → K[X]) (pair : Pairwise fun a b => IsCoprime (f a) (f b))
    (s : Finset ι) (k : ℕ) :
    R.r (productImage T f (s,k)) + ∑ p ∈ s, ((R.law f pair).primary p).w k = 1 := by
  have h := R.rank_prod (fun p => f p ^ k) (fun _ _ h => (pair h).pow) s
  have e := R.nullity (∏ p ∈ s, f p ^ k) R.ok_top
  rw [top_inf_eq, R.top, Submodule.map_top, h, add_comm] at e
  simpa only [productImage, law, profile, level, map_pow] using e.symm

theorem rank_free (H : R.Infima ι) (f : ι → K[X])
    (pair : Pairwise fun a b => IsCoprime (f a) (f b)) :
    R.r (freePart T f) = (R.law f pair).weights.generic := by
  let D := R.law f pair
  change _ = 1 - ∑' p, D.weights.mass p
  apply le_antisymm
  · rw [le_sub_comm]
    apply Real.tsum_le_of_sum_le D.weights.mass_nonneg
    intro s
    have h : Tendsto (fun k => ∑ p ∈ s, (D.primary p).w k)
        atTop (𝓝 (∑ p ∈ s, (D.primary p).mass)) :=
      tendsto_finset_sum s (fun p _ => (D.primary p).tendsto_mass)
    apply le_of_tendsto h
    apply Eventually.of_forall
    intro k
    have le := R.mono (show freePart T f ≤ productImage T f (s,k) from iInf_le _ _)
    have e := R.rank_product f pair s k
    dsimp only [D]
    linarith
  apply H.bound _ (product_anti T f) (R.ok_product f)
  rintro ⟨s,k⟩
  have h : ∑ p ∈ s, (D.primary p).w k ≤ ∑' p, D.weights.mass p :=
    (sum_le_sum (fun p _ => (D.primary p).w_le_mass k)).trans
      (D.weights.mass_series.sum_le_tsum s (fun p _ => D.weights.mass_nonneg p))
  have e := R.rank_product f pair s k
  dsimp only [D] at *
  linarith

theorem generic_iff (strict : R.Strict) (H : R.Infima ι) (f : ι → K[X])
    (pair : Pairwise fun a b => IsCoprime (f a) (f b)) :
    0 < (R.law f pair).weights.generic ↔ ⊥ < freePart T f := by
  rw [← R.rank_free H f pair, ← R.bot]
  exact ⟨fun h => lt_of_le_not_ge bot_le (fun e => h.not_ge (R.mono e)),
    strict R.ok_bot (H.meet _ (product_anti T f) (R.ok_product f))⟩

end Ranked

namespace Conjugacy
variable {T : Module.End K V} {U : Module.End K W}
  (g : V ≃ₗ[K] W) (h : ∀ x, g (T x) = U (g x))
include h

theorem evaluate (p : K[X]) (v : V) : g (aeval T p v) = aeval U p (g v) := by
  have pow (n : ℕ) : g ((T ^ n) v) = (U ^ n) (g v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, pow]

theorem level_map (p : K[X]) (k : ℕ) :
    (level (aeval T p) k).map g.toLinearMap = level (aeval U p) k := by
  rw [level, level, ← map_pow, ← map_pow]
  ext y
  obtain ⟨x, rfl⟩ := g.surjective y
  rw [Submodule.mem_map, LinearMap.mem_ker, ← evaluate g h, map_eq_zero_iff g g.injective, ← LinearMap.mem_ker]
  constructor
  · rintro ⟨v,hv,he⟩
    rwa [← g.injective he]
  exact fun hx => ⟨x, hx, rfl⟩

theorem lower_map (p : K[X]) (k : ℕ) :
    (lower (aeval T p) k).map g.toLinearMap = lower (aeval U p) k := by
  have e : g.toLinearMap.comp (aeval T p) = (aeval U p).comp g.toLinearMap :=
    LinearMap.ext (evaluate g h p)
  rw [lower, lower, Submodule.map_sup, level_map g h, ← Submodule.map_comp, e,
    Submodule.map_comp, level_map g h]

theorem free_map (f : ι → K[X]) :
    (freePart T f).map g.toLinearMap = freePart U f := by
  rw [freePart, freePart, Submodule.map_iInf _ g.injective]
  apply iInf_congr
  intro s
  let p := ∏ i ∈ s.1, f i ^ s.2
  change (LinearMap.range (aeval T p)).map g.toLinearMap = LinearMap.range (aeval U p)
  ext y
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨g v,(evaluate g h p v).symm⟩
  rintro ⟨w,rfl⟩
  obtain ⟨v,rfl⟩ := g.surjective w
  exact ⟨_,⟨v,rfl⟩,evaluate g h p v⟩

theorem atoms (R : Ranked T) (S : Ranked U) (hr : R.Strict) (hs : S.Strict) (p : K[X]) (k : ℕ) :
    0 < (R.profile p).weight k ↔ 0 < (S.profile p).weight k := by
  rw [R.support_iff hr, S.support_iff hs,
    ← Submodule.map_lt_map_iff_of_injective (f := g.toLinearMap) g.injective,
    lower_map g h, level_map g h]

theorem generic (R : Ranked T) (S : Ranked U) (hr : R.Strict) (hs : S.Strict)
    (HR : R.Infima ι) (HS : S.Infima ι)
    (f : ι → K[X]) (pair : Pairwise fun a b => IsCoprime (f a) (f b)) :
    0 < (R.law f pair).weights.generic ↔ 0 < (S.law f pair).weights.generic := by
  rw [R.generic_iff hr HR, S.generic_iff hs HS,
    ← Submodule.map_lt_map_iff_of_injective (f := g.toLinearMap) g.injective,
    Submodule.map_bot, free_map g h]

end Conjugacy
end Graviterra.Primary

#print axioms Graviterra.Primary.Ranked.rank_free
#print axioms Graviterra.Primary.Conjugacy.atoms
#print axioms Graviterra.Primary.Conjugacy.generic
