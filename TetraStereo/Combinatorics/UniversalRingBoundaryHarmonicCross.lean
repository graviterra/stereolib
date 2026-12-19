import TetraStereo.Combinatorics.UniversalRingBoundaryHarmonicModes

/-!
# Recovering a common reflection from one- and two-mode frontiers

To compare two cyclic characters, raise them to positive powers that
agree and have order the gcd of their orders. These exponents depend
only on the characters. The realness of the corresponding mixed monomial
then tests the exact compatibility congruence on the two reflection axes.
-/
noncomputable section
namespace TetraStereo.Combinatorics.RingBoundary.Harmonic

variable {n a b : ℕ} {χ ψ x y : ℂ}

def Matched (χ ψ : ℂ) (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ χ^a = ψ^b ∧ orderOf (χ^a) = Nat.gcd (orderOf χ) (orderOf ψ)

/-- Exponents need never exceed the two original orders. -/
theorem matched_exists (hc : IsOfFinOrder χ) (hd : IsOfFinOrder ψ) :
    ∃ a b, Matched χ ψ a b ∧ a ≤ orderOf χ ∧ b ≤ orderOf ψ := by
  let g := Nat.gcd (orderOf χ) (orderOf ψ)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hc.orderOf_pos
  haveI : NeZero g := ⟨hg.ne'⟩
  have u : g ∣ orderOf χ := Nat.gcd_dvd_left _ _
  have v : g ∣ orderOf ψ := Nat.gcd_dvd_right _ _
  let p := orderOf χ / g
  let q := orderOf ψ / g
  have hp : 0 < p := Nat.div_pos (Nat.le_of_dvd hc.orderOf_pos u) hg
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd.orderOf_pos v) hg
  have ho : orderOf (χ^p) = g := orderOf_pow_orderOf_div hc.orderOf_pos.ne' u
  have hψ : IsPrimitiveRoot (ψ^q) g :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_pow_orderOf_div hd.orderOf_pos.ne' v)
  have hχ : IsPrimitiveRoot (χ^p) g := IsPrimitiveRoot.iff_orderOf.mpr ho
  obtain ⟨k,hk,he⟩ := hψ.eq_pow_of_pow_eq_one hχ.pow_eq_one
  obtain ⟨l,hl,hlg,eq⟩ : ∃ l, 0 < l ∧ l ≤ g ∧ (ψ^q)^l = χ^p := by
    by_cases hz : k = 0
    · rw [hz,pow_zero] at he
      exact ⟨g,hg,le_rfl,hψ.pow_eq_one.trans he⟩
    exact ⟨k,Nat.pos_of_ne_zero hz,hk.le,he⟩
  refine ⟨p,q*l,⟨hp,Nat.mul_pos hq hl,by rw [pow_mul,eq],ho⟩,Nat.div_le_self _ _,?_⟩
  exact (Nat.mul_le_mul_left q hlg).trans_eq (Nat.div_mul_cancel v)

def mixed (a b : ℕ) (x y : ℂ) := x^a * star (y^b)

private theorem edge_iff :
    measure 1 (mixed a b x y) ∈ frontier (Set.range (measure 1)) ↔
      x^a * star (y^b) = y^b * star (x^a) := by
  rw [boundary_iff Nat.zero_lt_one, ← pow_iff Nat.zero_lt_one, pow_one, pow_one,
    mixed, star_mul, star_star]

private theorem power_fit {k : ℕ} (h : Fits χ x k) (a : ℕ) :
    x^a = (χ^a)^k * star (x^a) := by
  unfold Fits at h
  rw [← pow_mul, Nat.mul_comm, pow_mul, star_pow, ← mul_pow, h]

private theorem axes {k l : ℕ} (hm : Matched χ ψ a b) (hx : Fits χ x k) (hy : Fits ψ y l) :
    measure 1 (mixed a b x y) ∈ frontier (Set.range (measure 1)) ↔
      (χ^a)^k * (star (x^a) * star (y^b)) = (χ^a)^l * (star (x^a) * star (y^b)) := by
  have ex : x^a * star (y^b) = (χ^a)^k * (star (x^a) * star (y^b)) := by
    rw [← mul_assoc, ← power_fit hx]
  have ey : y^b * star (x^a) = (χ^a)^l * (star (x^a) * star (y^b)) := by
    rw [hm.2.2.1,mul_comm (star (x^a)),← mul_assoc, ← power_fit hy]
  rw [edge_iff, ex, ey]

private theorem merge (hn : 0 < n) (hc : χ^n = 1) (hd : ψ^n = 1)
    (hm : Matched χ ψ a b) {k l : Fin n} (hx : Fits χ x k.val) (hy : Fits ψ y l.val)
    (e : measure 1 (mixed a b x y) ∈ frontier (Set.range (measure 1))) :
    ∃ r : Fin n, Fits χ x r.val ∧ Fits ψ y r.val := by
  by_cases hz : x = 0
  · exact ⟨l,by simp [Fits,hz],hy⟩
  by_cases hw : y = 0
  · exact ⟨k,hx,by simp [Fits,hw]⟩
  have hχ := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hc⟩
  have hψ := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hd⟩
  have hp : IsOfFinOrder (χ^a) := isOfFinOrder_pow.mpr (.inl hχ)
  have eq := hp.pow_eq_pow_iff_modEq.mp (mul_right_cancel₀
    (mul_ne_zero (star_ne_zero.mpr (pow_ne_zero a hz)) (star_ne_zero.mpr (pow_ne_zero b hw)))
    ((axes hm hx hy).mp e))
  rw [hm.2.2.2] at eq
  obtain ⟨r,hr,hs⟩ := Nat.chineseRemainder' eq
  refine ⟨⟨r%n,Nat.mod_lt _ hn⟩,(fits_iff hχ hx _).mpr ?_,(fits_iff hψ hy _).mpr ?_⟩
  · rw [period,if_neg hz]
    exact ((Nat.mod_modEq r n).of_dvd (orderOf_dvd_of_pow_eq_one hc)).trans hr
  · rw [period,if_neg hw]
    exact ((Nat.mod_modEq r n).of_dvd (orderOf_dvd_of_pow_eq_one hd)).trans hs

/-- Each one-mode condition uses its own realizable range. A mixed
reading uses the universal real-axis test, the frontier for order one. -/
theorem common_frontiers_iff {ι : Type*} [Fintype ι] (hn : 0 < n)
    (χ z : ι → ℂ) (hχ : ∀ i, χ i ^ n = 1) (a b : ι → ι → ℕ)
    (hm : ∀ i j, Matched (χ i) (χ j) (a i j) (b i j)) :
    (∃ k : Fin n, ∀ i, Fits (χ i) (z i) k.val) ↔
      (∀ i, measure (orderOf (χ i)) (z i) ∈ frontier (Set.range (measure (orderOf (χ i))))) ∧
      ∀ i j, measure 1 (mixed (a i j) (b i j) (z i) (z j)) ∈ frontier (Set.range (measure 1)) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨fun i => (mode_iff hn (hχ i) _).mpr ⟨k,h i⟩,
      fun i j => (axes (hm i j) (h i) (h j)).mpr rfl⟩
  · rintro ⟨single,pairs⟩
    apply (pairwise_iff hn χ z hχ).mpr
    intro i j
    obtain ⟨k,hk⟩ := (mode_iff hn (hχ i) _).mp (single i)
    obtain ⟨l,hl⟩ := (mode_iff hn (hχ j) _).mp (single j)
    exact merge hn (hχ i) (hχ j) (hm i j) hk hl (pairs i j)

assert_kernel_only matched_exists
assert_kernel_only common_frontiers_iff

end TetraStereo.Combinatorics.RingBoundary.Harmonic

