import TetraStereo.Combinatorics.FourLawExtension
import Mathlib.Data.ZMod.Units

/-! Three occupied residue classes in the triple data force the primitive
pair phase to be a root of unity, without a fourth-order support test. -/

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

private theorem slide_six_units (n j δ : ℕ) (hn : n ≠ 0)
    (ok : δ = 6 ∨ (δ = 2 ∧ j = 2)) :
    ∃ u v : ℕ, u.Coprime n ∧ v.Coprime n ∧ (u+δ).Coprime n ∧ u+v ≡ 2*j [MOD n] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,1,by simp,by simp,by simp,Nat.modEq_one⟩
  | prime_pow p k hp hk =>
    have hu : ∃ u : ℕ, 0 < u ∧ u < p ∧ ¬ p ∣ u+δ ∧ (2*j)%p ≠ u := by
      have two := hp.two_le
      by_cases h : p = 2
      · subst p
        exact ⟨1,by decide,by decide,by omega,by omega⟩
      by_cases h3 : p = 3
      · subst p
        rcases ok with h|⟨h,e⟩
        · by_cases q : (2*j)%3 = 1
          · exact ⟨2,by decide,by decide,by omega,by omega⟩
          exact ⟨1,by decide,by decide,by omega,q⟩
        exact ⟨2,by decide,by decide,by omega,by omega⟩
      have op := hp.eq_two_or_odd.resolve_left h
      have big : 5 ≤ p := by omega
      rcases ok with rfl|⟨rfl,rfl⟩
      · by_cases q : (2*j)%p = 2
        · by_cases seven : p = 7
          · subst p
            exact ⟨3,by decide,by decide,by decide,by omega⟩
          exact ⟨1,by decide,by omega,fun d => seven
            ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp d),by omega⟩
        refine ⟨2,by decide,by omega,?_,q⟩
        exact fun d => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2^3 from d)))
      exact ⟨1,by decide,by omega,fun d => by have := Nat.le_of_dvd (by decide) d;omega,
        by rw [Nat.mod_eq_of_lt (by omega)];decide⟩
    obtain ⟨u,hu,hlt,hd',hj⟩ := hu
    have dvd := dvd_pow_self p hk.ne'
    have bound := Nat.le_of_dvd (pow_pos hp.pos k) dvd
    let v := 2*j + p^k - u
    have eq : u+v = 2*j+p^k := by unfold v;omega
    have hv : ¬ p ∣ v := by
      intro h
      apply hj
      have a := congrArg (· % p) eq
      simpa [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.mod_eq_zero_of_dvd dvd,
        Nat.mod_eq_of_lt hlt] using a.symm
    refine ⟨u,v,hp.coprime_pow_of_not_dvd (fun h => not_le.mpr hlt (Nat.le_of_dvd hu h)),
      hp.coprime_pow_of_not_dvd hv,hp.coprime_pow_of_not_dvd hd',?_⟩
    rw [eq];simp [Nat.ModEq]
  | coprime a b ha hb co ia ib =>
    obtain ⟨u,v,hu,hv,hup,h⟩ := ia (by omega)
    obtain ⟨w,z,hw,hz,hwp,g⟩ := ib (by omega)
    obtain ⟨r,ru,rw'⟩ := Nat.chineseRemainder co u w
    obtain ⟨s,sv,sz⟩ := Nat.chineseRemainder co v z
    exact ⟨r,s,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans hu,rw'.gcd_eq.trans hw⟩,
      Nat.coprime_mul_iff_right.mpr ⟨sv.gcd_eq.trans hv,sz.gcd_eq.trans hz⟩,
      Nat.coprime_mul_iff_right.mpr
        ⟨(ru.add_right δ).gcd_eq.trans hup,(rw'.add_right δ).gcd_eq.trans hwp⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp
        ⟨(ru.add sv).trans h,(rw'.add sz).trans g⟩⟩

section
variable {G I : Type} [AddCommGroup G] [Fintype G]
    {x y : G → I → ℂ} {s : AddChar G ℂ}

/-- A two-input representation at every even multiple can be advanced
by six at cost four, preserving its actual phase. -/
private theorem slide_six (hx : Rational x) (eq : Deck 4 x y)
    {i : I} (h : coeff x s i ≠ 0) {j δ : ℕ} {c d : ℂ}
    (step : Wave x y 2 (δ • s) d)
    (before : Wave x y 2 ((2*j) • s) c)
    (ok : δ = 6 ∨ (δ = 2 ∧ j = 2)) :
    Wave x y 2 ((2*j+δ) • s) (c*d) := by
  obtain ⟨u,v,hu,hv,hu',hj⟩ := slide_six_units (Fintype.card G) j δ Fintype.card_ne_zero ok
  have nu := hx.unit s i hu h
  have nv := hx.unit s i hv h
  have nu' := hx.unit s i hu' h
  have f : u • s + v • s = (2*j) • s := by
    rw [← add_smul]
    ext a
    simp only [AddChar.nsmul_apply,← s.map_nsmul_eq_pow]
    exact congrArg s (nsmul_eq_nsmul_iff_modEq.mpr (hj.of_dvd addOrderOf_dvd_card))
  have a := Wave.base (y := y) i nu
  have b := Wave.base (y := y) i nv
  have a' := Wave.base (y := y) i nu'
  obtain ⟨_,bw⟩ := Wave.inverse_pair (y := y) hx _ _ i nu nv
  rw [← f] at before
  have e1 := before.compare (a.mul b) bw eq (by decide) (by decide)
  have ab := a.mul step
  rw [← add_smul] at ab
  have e2 := ab.compare a' (Wave.base i (hx.neg _ _ nu')) eq (by decide) (by decide)
  have out := a'.mul b
  rw [← add_smul,add_right_comm,add_smul (u+v),add_smul u v,f,← add_smul] at out
  rw [e1,mul_right_comm,e2]
  exact out

private theorem stride_six (hx : Rational x) (eq : Deck 4 x y)
    {i : I} (h : coeff x s i ≠ 0) {j : ℕ} {c d : ℂ}
    (step : Wave x y 2 (6 • s) d) (base : Wave x y 2 ((2*j) • s) c) (k : ℕ) :
    Wave x y 2 ((6*k+2*j) • s) (c*d^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    rw [show 6*k+2*j = 2*(3*k+j) by omega] at ih
    have r := slide_six hx eq h step ih (Or.inl rfl)
    rw [show 6*(k+1)+2*j = 2*(3*k+j)+6 by omega,pow_succ,← mul_assoc]
    exact r

theorem pair_stride (hx : Rational x) (eq : Deck 4 x y)
    {i : I} (h : coeff x s i ≠ 0) :
    ∃ c d : ℂ, d = c * ratio x y s i ^ 2 ∧
      (∀ k : ℕ, Wave x y 2 ((6*k) • s) (d^k)) ∧
      (∀ k : ℕ, Wave x y 2 ((6*k+2) • s) (ratio x y s i ^ 2*d^k)) ∧
      (∀ k : ℕ, Wave x y 2 ((6*k+4) • s) (c*d^k)) := by
  have base := Wave.base (y := y) i h
  have two := base.mul base
  rw [← two_smul ℕ s,← sq] at two
  obtain ⟨c,four⟩ := Wave.even (y := y) hx i h 2
  have six := slide_six hx eq h two four (.inr ⟨rfl,rfl⟩)
  refine ⟨c,_,rfl,fun k => ?_,stride_six (j := 1) hx eq h six two,
    stride_six hx eq h six four⟩
  have z : Wave x y 2 ((2*0) • s) 1 := by rw [mul_zero,zero_nsmul];exact Wave.identity
  simpa only [mul_zero,add_zero,one_mul] using stride_six hx eq h six z k

assert_kernel_only pair_stride
end

variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool} {s : AddChar (Steps p) ℂ}

/-- After the three chosen modes have been ordered, both successive increments
are 2 modulo 6 in units of s. -/
def Triangle (v : ZMod p → Bool) (s : AddChar (Steps p) ℂ) : Prop :=
  ∃ t : AddChar (Steps p) ℂ, ∃ k l : ℕ,
    Live v t ∧ Live v (t + (6*k+2) • s) ∧ Live v (t + (6*(k+l)+4) • s)

private theorem triple_link (hp : Odd p) (same : wt v = wt w) (eq : scans 10 v = scans 10 w)
    {t r : AddChar (Steps p) ℂ} {c : ℂ}
    (d : Wave (light 2 v) (light 2 w) 2 s c)
    {i j : Channel p 3} (nt : coeff (light 3 v) t i ≠ 0)
    (nr : coeff (light 3 v) r j ≠ 0) (sum : t+s=r) :
    ratio (light 3 v) (light 3 w) r j = c * ratio (light 3 v) (light 3 w) t i := by
  have ev : Even 10 := by decide
  have ub := no_tie hp v
  have deck : Deck 2 (light 3 v) (light 3 w) := light_deck ev (by decide) same ub eq
  have inv := Wave.base (y := light 3 w) j ((light_rat 3 v).neg _ _ nr)
  have A := (Wave.base i nt).mul inv
  rw [show t + -r = -s by rw [← sum];abel] at A
  have B := (Wave.base j nr).mul inv
  rw [add_neg_cancel] at B
  have f := B.closed deck (by decide)
  have e := mixed_closed ev same ub eq d A (by decide)
  rw [← mul_assoc] at e
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one f) (f.trans e.symm)

private theorem triangle_scalar {a b c r d t : ℂ} {k l m : ℕ} (nz : a ≠ 0)
    (h1 : b = r^2*d^k*a) (h2 : c = r^2*d^l*b) (h3 : c = t*d^(k+l)*a)
    (step : d = t*r^2) (root : d^m = 1) (pos : 0 < m) : r^(6*m) = 1 := by
  have nd : d ≠ 0 := by intro e;rw [e,zero_pow pos.ne'] at root;exact zero_ne_one root
  have ht : t = r^4 := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (k+l) nd) nz)
    calc
      t * (d^(k+l)*a) = c := by rw [← mul_assoc,← h3]
      _ = r^4 * (d^(k+l)*a) := by rw [h2,h1,pow_add];ring
  rw [step,ht,← pow_add] at root
  rw [pow_mul]
  exact root

/-- The three-residue condition rules out the exceptional orbit phase
even when there is no coefficient at 6 modulo 12 through four sites. -/
theorem triangle_torsion (hp : Odd p) (same : wt v = wt w) (eq : scans 10 v = scans 10 w)
    {i : Channel p 2} (ns : coeff (light 2 v) s i ≠ 0)
    {m : ℕ} (hm : 0 < m) (kill : m • s = 0) (tag : Triangle v s) :
    ratio (light 2 v) (light 2 w) s i ^ (6*m) = 1 := by
  have ev : Even 10 := by decide
  have ub := no_tie hp v
  have pairs : Deck 4 (light 2 v) (light 2 w) := light_deck ev (by decide) same ub eq
  have triples : Deck 2 (light 3 v) (light 3 w) := light_deck ev (by decide) same ub eq
  obtain ⟨c,d,hd,z,A,B⟩ := pair_stride (light_rat 2 v) pairs ns
  obtain ⟨t,k,l,⟨i₀,h₀⟩,⟨i₁,h₁⟩,⟨i₂,h₂⟩⟩ := tag
  have edge : t + (6*k+2) • s + (6*l+2) • s = t + (6*(k+l)+4) • s := by
    rw [add_assoc,← add_smul,show 6*k+2+(6*l+2) = 6*(k+l)+4 by omega]
  have e1 := triple_link hp same eq (A k) h₀ h₁ rfl
  have e2 := triple_link hp same eq (A l) h₁ h₂ edge
  have e3 := triple_link hp same eq (B (k+l)) h₀ h₂ rfl
  have w0 := z m
  rw [mul_smul,kill,nsmul_zero] at w0
  have nz : ratio (light 3 v) (light 3 w) t i₀ ≠ 0 := by
    apply div_ne_zero _ h₀
    intro bad
    have h := pair_identity triples le_rfl t i₀
    rw [bad,zero_mul] at h
    exact mul_ne_zero h₀ ((light_rat 3 v).neg _ _ h₀) h
  exact triangle_scalar nz e1 e2 e3 hd (w0.closed pairs (by decide)) hm

assert_kernel_only triangle_torsion

theorem triangle_tie (hp : Odd p) (g : Steps p) (hg : Binary.Generated g)
    (ord : orderOf (s g) = (p-1)/2) (one : Seen v 2 s)
    (test : 6 ∣ (p-1)/2 → Triangle v s)
    (same : wt v = wt w) (eq : scans 10 v = scans 10 w) : v ∈ views w := by
  by_cases six : 6 ∣ (p-1)/2
  · obtain ⟨i,ns⟩ := one
    have hx := light_rat 2 v
    have hy := light_rat 2 w
    have hm := root_order s g
    have kill := Binary.period hg s
    have ev : Even 10 := by decide
    have ub := no_tie hp v
    let r := ratio (light 2 v) (light 2 w) s i
    have he : 2 ∣ orderOf (s g) := by omega
    have root : r ^ orderOf (s g) = 1 :=
      Binary.even_descend hx hy ns (Nat.mul_pos (by decide : 0 < 6) hm) (dvd_mul_left _ 6)
        kill he (triangle_torsion hp same eq ns hm kill (test six)) (div_mul_cancel₀ _ ns).symm
    haveI : NeZero (orderOf (s g)) := ⟨hm.ne'⟩
    have gen : IsPrimitiveRoot (s g) (orderOf (s g)) := IsPrimitiveRoot.iff_orderOf.mpr rfl
    obtain ⟨l,_,hl⟩ := gen.eq_pow_of_pow_eq_one root
    let u := l • g
    have hu : s u = r := by rw [show u=l • g from rfl,s.map_nsmul_eq_pow,hl]
    have triples : Deck 2 (light 3 v) (light 3 w) := light_deck ev (by decide) same ub eq
    have reversed : w ∈ views v := by
      apply Select.from_even hp (-u)
      intro t h
      rw [neg_neg]
      obtain ⟨z,rfl⟩ := Binary.multiple (s := s) hg
        (show orderOf (t g) ∣ orderOf (s g) by rw [ord]; exact even_order_dvd hp g h)
      have W := three_pair_powers hx hy ns hm kill root z
      change Wave (light 2 v) (light 2 w) 3 _ (r^z) at W
      rw [← hu,← AddChar.nsmul_apply] at W
      apply coherent_of_inverse triples
      intro j nj
      exact mixed_closed ev same ub eq W (Wave.base j ((light_rat 3 v).neg _ _ nj)) (by decide)
    exact cap p _ _ (view_eq reversed _).symm
  exact full_pair_ten_tie hp g hg ord one (fun h => (six h).elim) same eq

theorem triangle_ten (hp : Odd p) (two : pairFourier (ones v) 2 ≠ 0)
    (test : 6 ∣ (p-1)/2 → Triangle v (mode p 2)) (w : ZMod p → Bool) :
    parityCounts 10 v = parityCounts 10 w ↔ v ∈ views w := by
  by_cases h : (ones v).card ≤ 10
  · exact minority (by decide) (by decide) (.inl h)
  have big : 10 < p := by
    have le : (ones v).card ≤ p := by simpa [ZMod.card] using card_le_univ (ones v)
    omega
  obtain ⟨g,hg⟩ := Binary.generator (G := Steps p)
  have nz : mode p 2 ≠ 0 := by
    intro e
    apply mode_pos_nontrivial g hg 2 (by decide) (by omega)
    rw [e,AddChar.zero_apply]
  let i : Channel p 2 := ⟨[0,1],by simp⟩
  have one : Seen v 2 (mode p 2) := ⟨i,negative_live 2 nz two⟩
  have tie := fun {z} => triangle_tie (w := z) hp g hg (mode_two_order hp g hg) one test
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun u => view_eq u _⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 10) eq.symm) with e|e
  · exact tie e eq
  have f := tie e (eq.trans (view_eq (complement w) _).symm)
  exact cap p _ _ ((view_eq f _).trans (view_eq (complement w) _))

assert_kernel_only triangle_ten
#print axioms triangle_ten

end
end TetraStereo.Four.Law.Spectral.Split.Fourfold

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool}

private theorem step_card (p : ℕ) [Fact p.Prime] : Fintype.card (Steps p) = p-1 := by
  unfold Steps
  rw [Fintype.card_additive,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]

private theorem lift_twelve {n a : ℕ} (pos : 0 < n) (dvd : 12 ∣ n) (ha : a.Coprime 12) :
    ∃ u : ℕ, u.Coprime n ∧ u ≡ a [MOD 12] := by
  haveI : NeZero n := ⟨pos.ne'⟩
  obtain ⟨r,hr⟩ := ZMod.unitsMap_surjective dvd (ZMod.unitOfCoprime a ha)
  refine ⟨r.val.val,ZMod.val_coe_unit_coprime r,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_val,← ZMod.unitsMap_val dvd,hr,
    ZMod.coe_unitOfCoprime]

private theorem live_residue {i a b : ℕ}
    (dvd : 12 ∣ p-1) (live : Live v (mode p i))
    (unit : a.Coprime 12) (res : (a*i)%12=b) :
    ∃ j : ℕ, j%12=b ∧ Live v (mode p j) := by
  obtain ⟨u,hu,modu⟩ := lift_twelve (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) dvd unit
  obtain ⟨l,hl⟩ := live
  refine ⟨u*i,Eq.trans (modu.mul_right i) res,l,?_⟩
  rw [mode,mul_smul]
  exact (light_rat 3 v).unit _ _ (by rw [step_card]; exact hu) hl

private theorem higher_live {i : ℕ} (dvd : 12 ∣ p-1)
    (live : Live v (mode p i)) (b : ℕ) :
    ∃ j : ℕ, b ≤ j ∧ j%12=i%12 ∧ Live v (mode p j) := by
  have pos := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have le := Nat.le_mul_of_pos_right b pos
  have dm : 12 ∣ b*(p-1) := dvd_mul_of_dvd_right dvd b
  refine ⟨i+b*(p-1),by omega,by omega,?_⟩
  have z : (p-1) • mode p 1 = 0 := by
    ext x
    rw [← step_card p,AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero]
    simp
  rw [mode,one_smul] at z
  rw [mode_add];unfold mode;rw [mul_smul,z,nsmul_zero,add_zero]; exact live

theorem triangle_of_mixed (dvd : 12 ∣ p-1)
    {i j : ℕ} (oi : Odd i) (oj : Odd j) (di : 3 ∣ i) (dj : ¬3 ∣ j)
    (li : Live v (mode p i)) (lj : Live v (mode p j)) :
    Triangle v (mode p 2) := by
  obtain ⟨x,hx⟩ := oi
  obtain ⟨y,hy⟩ := oj
  obtain ⟨c,hc,lc⟩ : ∃ c, c%12=9 ∧ Live v (mode p c) := by
    by_cases h : i%12=9
    · exact ⟨i,h,li⟩
    exact live_residue (a := 7) dvd li (by decide) (by omega)
  obtain ⟨a,ha,la⟩ : ∃ a, a%12=1 ∧ Live v (mode p a) := by
    have cases : j%12=1 ∨ j%12=5 ∨ j%12=7 ∨ j%12=11 := by omega
    rcases cases with h|h|h|h
    · exact ⟨j,h,lj⟩
    · exact live_residue (a := 5) dvd lj (by decide) (by omega)
    · exact live_residue (a := 7) dvd lj (by decide) (by omega)
    exact live_residue (a := 11) dvd lj (by decide) (by omega)
  obtain ⟨b,hb,lb⟩ := live_residue (a := 5) (b := 5) dvd la (by decide) (by omega)
  obtain ⟨B,geB,rB,lB⟩ := higher_live dvd lb a
  obtain ⟨C,geC,rC,lC⟩ := higher_live dvd lc B
  let k := (B-a)/12
  let l := (C-B)/12
  have ek : a + (6*k+2)*2 = B := by unfold k;omega
  have el : a + (6*(k+l)+4)*2 = C := by unfold k l;omega
  refine ⟨mode p a,k,l,la,?_,?_⟩
  · unfold mode
    rw [← mul_smul,← add_smul,ek]
    exact lB
  unfold mode
  rw [← mul_smul,← add_smul,el]
  exact lC

/-- Two odd triple frequencies on either side of divisibility by three
suffice, with no further hypothesis at the primes above three. -/
theorem primitive_mixed_ten (hp : Odd p) (two : pairFourier (ones v) 2 ≠ 0)
    (mix : 12 ∣ p-1 → ∃ i j : ℕ, Odd i ∧ Odd j ∧ 3 ∣ i ∧ ¬ 3 ∣ j ∧
      Live v (mode p i) ∧ Live v (mode p j)) (w : ZMod p → Bool) :
    parityCounts 10 v = parityCounts 10 w ↔ v ∈ views w := by
  apply triangle_ten hp two _ w
  intro six
  have dvd : 12 ∣ p-1 := by obtain ⟨k,hk⟩ := hp;omega
  obtain ⟨i,j,oi,oj,di,dj,li,lj⟩ := mix dvd
  exact triangle_of_mixed dvd oi oj di dj li lj

assert_kernel_only triangle_of_mixed
assert_kernel_only primitive_mixed_ten
#print axioms primitive_mixed_ten

end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
