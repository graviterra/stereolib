import TetraStereo.Combinatorics.FourLawPrimeEvidence
import TetraStereo.Combinatorics.FourLawSeriesEdges

namespace TetraStereo.Four.Series
noncomputable section
open Finset PowerSeries
open scoped Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K]

variable {p : ℕ} [Fact p.Prime] {f : PowerSeries (ZMod p)}

theorem nz_sub {a b : ℕ} (ha : a < p) (hb : b < p) (ne : a ≠ b) :
    (a:ZMod p) - b ≠ 0 := by
  intro h
  have w := congrArg ZMod.val (sub_eq_zero.mp h)
  rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at w
  exact ne w

theorem first_indices {s : Finset (ZMod p)} (pos : 0 < s.card) (lt : s.card < p)
    (asym3 : ∃ h : ZMod p, IsPrimitiveRoot h 3 ∧ s ≠ Midpoint.dilate h s)
    (asym2 : s ≠ Midpoint.refl s) :
    ∃ r d : ℕ, r ≤ s.card ∧ d ≤ s.card ∧ r%2=1 ∧ d%3 ≠ 0 ∧
      coeff r (jet s) ≠ 0 ∧ coeff d (jet s) ≠ 0 ∧
      (∀ i, coeff i (jet s) ≠ 0 → i%2=1 → r ≤ i) ∧
      (∀ i, coeff i (jet s) ≠ 0 → i%3 ≠ 0 → d ≤ i) := by
  classical
  have hs := nz _ pos lt
  have odd : ∃ i, i ≤ s.card ∧ i%2 = 1 ∧ coeff i (jet s) ≠ 0 := by
    by_contra! t
    apply asym2
    apply Midpoint.eq_of_sums (Midpoint.size_refl s).symm lt
    intro i hi
    unfold Midpoint.refl Midpoint.S
    rw [sum_image (Function.Injective.injOn neg_injective)]
    conv_rhs => enter [2,x]; rw [neg_pow]
    rw [← mul_sum]
    by_cases b : i%2=0
    · rw [even_sign b,one_mul]
    have z := jet_coeff hs (show i < p by omega)
    rw [t i hi (by omega),zero_mul,zero_mul] at z
    change Midpoint.S s i = (-1:ZMod p)^i * Midpoint.S s i
    rw [← z,mul_zero]
  have other : ∃ i, i ≤ s.card ∧ i%3 ≠ 0 ∧ coeff i (jet s) ≠ 0 := by
    by_contra! t
    obtain ⟨u,hu,ne⟩ := asym3
    have inj : Function.Injective (u * ·) := fun _ _ eq => mul_left_cancel₀ (hu.ne_zero (by decide)) eq
    apply ne
    apply Midpoint.eq_of_sums (card_image_of_injective s inj).symm lt
    intro i hi
    unfold Midpoint.S
    rw [sum_image inj.injOn]
    simp only [mul_pow,← mul_sum]
    by_cases b : i%3=0
    · have w := hu.pow_eq_one_iff_dvd i
      rw [w.mpr (Nat.dvd_of_mod_eq_zero b),one_mul]
    have z := jet_coeff hs (show i < p by omega)
    rw [t i hi b,zero_mul,zero_mul] at z
    change Midpoint.S s i = u^i * Midpoint.S s i
    rw [← z,mul_zero]
  obtain ⟨ra,rb,rc⟩ := Nat.find_spec odd
  obtain ⟨da,db,dc⟩ := Nat.find_spec other
  refine ⟨_,_,ra,da,rb,db,rc,dc,?_,?_⟩
  · intro i ni hi
    by_contra! lt'
    exact Nat.find_min odd lt' ⟨by omega,hi,ni⟩
  intro i ni hi
  by_contra! lt'
  exact Nat.find_min other lt' ⟨by omega,hi,ni⟩

private theorem ban_lead (h : Clean p f) (cen : coeff 1 f = 0)
    {n : ℕ} (lt : n < p) (ban : OddBan n)
    (sep : ∀ i j, i+j=n → 1 ≤ i → 1 ≤ j → coeff i f ≠ 0 → coeff j f ≠ 0 → False) :
    coeff n f = 0 := by
  have e := h.one lt ban
  rw [cen,zero_mul,add_zero,edge_odd h.unit ban.1,middle_zero 1 sep,add_zero] at e
  exact neg_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (nz _ (by unfold OddBan at ban; omega) lt))

private theorem equations (h : Clean p f) (cen : coeff 1 f = 0) {r d : ℕ}
    (lt : r+d < p) (rlo : 3 ≤ r) (dlo : 2 ≤ d)
    (ro : r%2=1) (re : r%3=0) (de : d%2=0) (dt : d%3 ≠ 0)
    (fr : ∀ i, coeff i f ≠ 0 → i%2=1 → r ≤ i)
    (fd : ∀ i, coeff i f ≠ 0 → i%3 ≠ 0 → d ≤ i) :
    (d : ZMod p) * r * (d - (r : ZMod p)) * (coeff r f * coeff d f)
      - 6 * (coeff 2 f * core f (r+d-2) 1 + coeff 3 f * core f (r+d-3) 0) = 0 := by
  have sep (n : ℕ) (hn : n ≤ r+d) (bn : OddBan n)
      (before : ∀ i < n, OddBan i → coeff i f = 0)
      (i j : ℕ) (sum : i+j=n) (pi : 1 ≤ i) (pj : 1 ≤ j)
      (ni : coeff i f ≠ 0) (nj : coeff j f ≠ 0) :
      n = r+d ∧ (i=r ∨ i=d) := by
    have a : ¬ OddBan i := fun hi => ni (before _ (by omega) hi)
    have b : ¬ OddBan j := fun hj => nj (before _ (by omega) hj)
    have ari := fr i ni
    have arj := fr j nj
    have adi := fd i ni
    have adj := fd j nj
    unfold OddBan at a b bn
    omega
  have early (n : ℕ) (hn : n < r+d) (bn : OddBan n) : coeff n f = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      apply ban_lead h cen (by omega) bn
      intro i j sum pi pj ni nj
      exact hn.ne (sep n hn.le bn (fun i hi => ih i hi (by omega)) i j sum pi pj ni nj).1
  have bn : OddBan (r+d) := by unfold OddBan; omega
  have md (q : ℕ) : middle f (r+d) q 1 =
      coeff r f * coeff d f * ((-1:ZMod p)^r * r.choose q + (-1:ZMod p)^d*d.choose q) :=
    middle_double q rfl (by omega) (by omega) (by omega)
      fun i j e a b u v => (sep _ le_rfl bn early i j e a b u v).2
  have e := h.one lt bn
  have g := h.three lt bn (by omega)
  rw [cen,zero_mul,add_zero,edge_odd h.unit bn.1, md,odd_sign ro,even_sign de,
    Nat.choose_one_right,Nat.choose_one_right,Nat.cast_add] at e
  rw [cen,zero_mul,add_zero,edge h.unit (by omega),md,odd_sign ro,even_sign de,odd_sign bn.1,
    Nat.choose_zero_succ, Nat.cast_zero] at g
  have c := bin3 (K:=ZMod p) (n:=r+d) (by omega)
  rw [Nat.cast_add] at c
  linear_combination
    (((r:ZMod p) + d)-1)*(((r:ZMod p)+d)-2)*e - 6*g -
    coeff (r+d) f * c - coeff r f * coeff d f * bin3 (K:=ZMod p) (n:=r) (by omega) +
    coeff r f * coeff d f * bin3 (K:=ZMod p) dlo

theorem first_pair (h : Clean p f) (cen : coeff 1 f = 0) {r d : ℕ}
    (lt : r+d < p) (ro : r%2=1) (dt : d%3 ≠ 0)
    (nr : coeff r f ≠ 0) (nd : coeff d f ≠ 0)
    (fr : ∀ i, coeff i f ≠ 0 → i%2=1 → r ≤ i)
    (fd : ∀ i, coeff i f ≠ 0 → i%3 ≠ 0 → d ≤ i) :
    coeff 2 f ≠ 0 ∧ coeff 3 f ≠ 0 := by
  have rlo : 3 ≤ r := by have : r ≠ 1 := fun e => nr (e.symm ▸ cen); omega
  have dlo : 2 ≤ d := by have : d ≠ 1 := fun e => nd (e.symm ▸ cen); omega
  have rs (i j : ℕ) (sum : i+j=r) (a : 1 ≤ i) (b : 1 ≤ j)
      (ni : coeff i f ≠ 0) (nj : coeff j f ≠ 0) : False := by
    have := fr i ni; have := fr j nj; omega
  have ds (i j : ℕ) (sum : i+j=d) (a : 1 ≤ i) (b : 1 ≤ j)
      (ni : coeff i f ≠ 0) (nj : coeff j f ≠ 0) : False := by
    have := fd i ni; have := fd j nj; omega
  have re : r%3=0 := by
    by_contra bad
    exact nr (ban_lead h cen (by omega) ⟨ro,bad⟩ rs)
  have de : d%2=0 := by
    by_contra bad
    exact nd (ban_lead h cen (by omega) ⟨by omega,dt⟩ ds)
  have a := equations h cen lt rlo dlo ro re de dt fr fd
  have c2 : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by omega) (by omega : 2 < p)
  have c3 : (3 : ZMod p) ≠ 0 := by simpa using nz 3 (by omega) (by omega : 3 < p)
  have pn := mul_ne_zero nr nd
  have rn := nz r (by omega) (by omega : r<p)
  have dn := nz d (by omega) (by omega : d<p)
  have dr := nz_sub (show d < p by omega) (show r < p by omega) (by omega)
  have h4 : d ≠ 4 := by
    intro bad
    have z := h.pair d (by omega) (by unfold Ban; omega)
    rw [edge_even h.unit (by omega) de,middle_zero 0 ds,add_zero] at z
    exact mul_ne_zero c2 nd z
  by_cases ec : d=2
  · subst d
    by_cases er : r=3
    · subst r; exact ⟨nd,nr⟩
    have z : coeff 3 f = 0 := by by_contra w; have := fr 3 w (by decide); omega
    rw [Nat.add_sub_cancel,edge_odd h.unit ro,middle_zero 1 rs,z] at a
    push_cast at a
    have w : (r:ZMod p)-5 ≠ 0 := by
      simpa using nz_sub (show r < p by omega) (show 5 < p by omega) (by omega)
    exfalso
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero c2 rn) w) pn
    linear_combination -a
  have z : coeff 2 f = 0 := by by_contra w; have := fd 2 w (by decide); omega
  rw [z, zero_mul, zero_add] at a
  exfalso
  by_cases er : r=3
  · subst r
    rw [Nat.add_sub_cancel_left,edge_even h.unit (by omega) de,middle_zero 0 ds] at a
    push_cast at a
    have w : (d:ZMod p)-4 ≠ 0 := by
      simpa using nz_sub (show d < p by omega) (show 4 < p by omega) h4
    have u : (d:ZMod p)+1 ≠ 0 := by simpa using nz (d+1) (by omega) (by omega : d+1<p)
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero c3 w) u) pn
    linear_combination a
  have z3 : coeff 3 f = 0 := by by_contra w; have := fr 3 w (by decide); omega
  rw [z3,zero_mul,mul_zero,sub_zero] at a
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero dn rn) dr) pn a

end
end TetraStereo.Four.Series
