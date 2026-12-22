import TetraStereo.Combinatorics.FourLawSZAutomatic

/-! Pair orbits and propagation for eight- and ten-site reconstruction. -/

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

section
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s : AddChar G ℂ} {m : ℕ}

/-- Two doubled inputs against two unit inputs give strict excess four
against two, without requiring the quadrupled output to be live. -/
theorem doubled_torsion (hx : Rational x) (eq : Deck 4 x y) {i l : I}
    (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0)
    (hm : 0 < m) (kill : m • s = 0) :
    ∃ d : ℕ, 0 < d ∧ ratio x y s i ^ d = 1 := by
  have low : Deck 3 x y := fun L h => eq L (by omega)
  obtain ⟨a,b,ha,hb,e⟩ := two_units m 2 hm.ne'
  refine Binary.orbit_torsion hx low ns hm kill (by decide : 2 < 4) ha hb (fun u hu => ?_)
  have ku : m • u • s = 0 := by rw [smul_comm,kill,nsmul_zero]
  have ns' := Binary.survives hx hm kill ns hu
  have n2' := Binary.survive_mul hx hm kill n2 hu
  have v := Binary.double_wave hx low ns' n2'
  have W := v.mul v
  rw [← add_smul,← pow_add] at W
  have na := Binary.survives hx hm ku ns' ha
  have nb := Binary.survives hx hm ku ns' hb
  have U := (Wave.base (y := y) i na).mul (Wave.base i nb)
  obtain ⟨_,inv⟩ := Wave.inverse_pair (y := y) hx _ _ i na nb
  have step := nsmul_eq_nsmul_iff_modEq.mpr
    (e.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ku))
  rw [← add_smul,step] at U inv
  exact W.compare U inv eq (by decide) (by decide)

theorem doubled_powers (hx : Rational x) (hy : Rational y) (eq : Deck 4 x y)
    {i : I} (ns : coeff x s i ≠ 0)
    (hm : 0 < m) (kill : m • s = 0)
    (dbl : 2 ∣ m → ∃ l, coeff x (2 • s) l ≠ 0) :
    Powers x y s (ratio x y s i) := by
  have low : Deck 3 x y := fun L h => eq L (by omega)
  by_cases he : 2 ∣ m
  · obtain ⟨l,nl⟩ := dbl he
    exact Binary.even_powers hx hy low ns nl hm he kill (doubled_torsion hx eq ns nl hm kill)
  exact Binary.powers hx hy low ns hm (Nat.odd_iff.mpr (by omega)) kill

assert_kernel_only doubled_torsion
assert_kernel_only doubled_powers
end

variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}
    {s t : AddChar (Steps p) ℂ} {a b k : ℕ} {u : Steps p}

/-- All channels of length at most a at this frequency use the same step. -/
def Coherent (v w : ZMod p → Bool) (a : ℕ) (u : Steps p) (s : AddChar (Steps p) ℂ) : Prop :=
  ∀ i, coeff (light a w) s i = s u * coeff (light a v) s i

def Seen (v : ZMod p → Bool) (a : ℕ) (s : AddChar (Steps p) ℂ) : Prop :=
  ∃ i, coeff (light a v) s i ≠ 0

theorem Coherent.lower (co : Coherent v w a u s) (le : b ≤ a) :
    Coherent v w b u s := fun i => co ⟨i.val,i.property.trans le⟩

theorem Coherent.wave (co : Coherent v w a u s) (seen : Seen v a s) :
    Wave (light a v) (light a w) 1 s (s u) := by
  obtain ⟨i,hi⟩ := seen
  have W := Wave.base (y := light a w) i hi
  rwa [ratio,co i,mul_div_cancel_right₀ _ hi] at W

theorem inactive (deck : Deck 2 (light a v) (light a w)) (i : Channel p a)
    (hz : coeff (light a v) s i = 0) :
    coeff (light a w) s i = s u * coeff (light a v) s i := by
  have h := pair_identity deck le_rfl s i
  rw [hz,zero_mul] at h
  rw [hz,mul_zero]
  by_contra nz
  exact mul_ne_zero nz ((light_rat a w).neg _ _ nz) h.symm

theorem coherent_of_inverse (deck : Deck 2 (light a v) (light a w))
    (inv : ∀ i, coeff (light a v) s i ≠ 0 →
      s u * ratio (light a v) (light a w) (-s) i = 1) :
    Coherent v w a u s := by
  intro i
  by_cases h : coeff (light a v) s i = 0
  · exact inactive deck i h
  have b := Wave.base (y := light a w) i h
  have f := b.mul (Wave.base i ((light_rat a v).neg _ _ h))
  rw [add_neg_cancel] at f
  have e := inv i h
  have z := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e)
    ((f.closed deck (by decide)).trans e.symm)
  rw [← z,ratio,div_mul_cancel₀ _ h]

/-- Start with the cyclic subgroup of any active pair character with
a live double if its order is even. Then use sums of registered frequencies.
At a = 3 and k = 8, a triple can move by a pair. At a = 4 and k = 10,
two triples can additionally be summed and a fourth-order mode can move by a pair. -/
inductive Reach (v : ZMod p → Bool) (a k : ℕ) : AddChar (Steps p) ℂ → Prop where
  | orbit (s : AddChar (Steps p) ℂ) (j m : ℕ)
      (pos : 0 < m) (kill : m • s = 0) (input : Seen v 2 s)
      (dbl : 2 ∣ m → Seen v 2 (2 • s)) : Reach v a k (j • s)
  | shift {s t : AddChar (Steps p) ℂ}
      (left : Reach v a k s) (right : Reach v a k t)
      (hs : Seen v a s) (ht : Seen v 2 t) : Reach v a k (s+t)
  | sum {s t : AddChar (Steps p) ℂ} (b : ℕ) (le : b ≤ a) (cost : b*2+a ≤ k)
      (left : Reach v a k s) (right : Reach v a k t)
      (hs : Seen v b s) (ht : Seen v b t) : Reach v a k (s+t)

theorem reach_alignment (hp : Odd p) (ev : Even k) (lo : 3 ≤ a) (cost : 2*a+2 ≤ k)
    (same : wt v = wt w) (eq : scans k v = scans k w) :
    ∃ u, ∀ s, Reach v a k s → Coherent v w a u s := by
  have ub := no_tie hp v
  have pairs : Deck 4 (light 2 v) (light 2 w) := light_deck ev (by omega) same ub eq
  have deck : Deck 2 (light a v) (light a w) := light_deck ev (by omega) same ub eq
  obtain ⟨u,hu⟩ := common_shift pairs
  refine ⟨u,fun s path => ?_⟩
  induction path with
  | orbit s j m pos kill input dbl =>
    obtain ⟨i,ni⟩ := input
    have powers := doubled_powers (light_rat 2 v) (light_rat 2 w) pairs ni pos kill dbl
    have out := powers j
    rw [← hu _ _ powers,← AddChar.nsmul_apply] at out
    apply coherent_of_inverse deck
    intro l hl
    exact mixed_closed ev same ub eq out (Wave.base l ((light_rat a v).neg _ _ hl)) (by omega)
  | @shift s t _ _ hs ht ls lt =>
    have A := ls.wave hs
    have B := (lt.lower (by omega : 2 ≤ a)).wave ht
    apply coherent_of_inverse deck
    intro i hi
    have C := A.mul (Wave.base i ((light_rat a v).neg _ _ hi))
    rw [show s + -(s+t) = -t by abel] at C
    have e := mixed_closed ev same ub eq B C (by omega)
    rw [AddChar.add_apply,mul_assoc,mul_left_comm]
    exact e
  | @sum s t b le fee _ _ hs ht ls lt =>
    have C := ((ls.lower le).wave hs).mul ((lt.lower le).wave ht)
    rw [← AddChar.add_apply] at C
    apply coherent_of_inverse deck
    intro i hi
    exact mixed_closed ev same ub eq C (Wave.base i ((light_rat a v).neg _ _ hi)) (by omega)

assert_kernel_only reach_alignment

/-- This is a test on the reference alone. No phases, group factorization
or information about the rival is required. -/
def RouteTest (v : ZMod p → Bool) (a k : ℕ) : Prop :=
  ∀ s : AddChar (Steps p) ℂ, s (Select.rev p) = 1 → Live v s → Reach v a k s

theorem route_tie (hp : Odd p) (ev : Even k) (lo : 3 ≤ a) (cost : 2*a+2 ≤ k)
    (test : RouteTest v a k) (same : wt v = wt w) (eq : scans k v = scans k w) :
    v ∈ views w := by
  obtain ⟨u,hu⟩ := reach_alignment hp ev lo cost same eq
  have deck : Deck 2 (light 3 v) (light 3 w) :=
    light_deck ev (by omega) same (no_tie hp _) eq
  have reversed : w ∈ views v := by
    apply Select.from_even hp (-u)
    intro s hs i
    rw [neg_neg]
    by_cases nz : coeff (light 3 v) s i = 0
    · exact inactive deck i nz
    exact (hu s (test s hs ⟨i,nz⟩)).lower lo i
  exact cap p _ _ (view_eq reversed _).symm

theorem route_parity (hp : Odd p) (ev : Even k) (lo : 3 ≤ a) (cost : 2*a+2 ≤ k)
    (test : RouteTest v a k) (w : ZMod p → Bool) :
    parityCounts k v = parityCounts k w ↔ v ∈ views w := by
  rw [one_arity ev (by omega)]
  refine ⟨fun eq => ?_,fun h => view_eq h _⟩
  rcases wt_layer (project_scans (by omega : 2 ≤ k) eq.symm) with e|e
  · exact route_tie hp ev lo cost test e eq
  have f := route_tie hp ev lo cost test e (eq.trans (view_eq (complement w) _).symm)
  exact cap p _ _ ((view_eq f _).trans (view_eq (complement w) _))

theorem route_eight (hp : Odd p) (test : RouteTest v 3 8) (w : ZMod p → Bool) :
    parityCounts 8 v = parityCounts 8 w ↔ v ∈ views w :=
  route_parity hp (by decide) le_rfl (by decide) test w

theorem route_ten (hp : Odd p) (test : RouteTest v 4 10) (w : ZMod p → Bool) :
    parityCounts 10 v = parityCounts 10 w ↔ v ∈ views w :=
  route_parity hp (by decide) (by decide) (by decide) test w

theorem even_order_dvd (hp : Odd p) (g : Steps p) (hs : s (Select.rev p) = 1) :
    orderOf (s g) ∣ (p-1)/2 := by
  obtain ⟨r,hr⟩ := Fold.goes_down s hs
  rw [← hr,← Fold.size hp,orderOf_dvd_iff_pow_eq_one,← r.map_nsmul_eq_pow,card_nsmul_eq_zero]
  simp

/-- All even triple frequencies lie in this single pair orbit's subgroup. -/
theorem full_pair_eight (hp : Odd p) (g : Steps p) (hg : Binary.Generated g)
    (ord : orderOf (s g) = (p-1)/2) (one : Seen v 2 s)
    (dbl : 2 ∣ (p-1)/2 → Seen v 2 (2 • s)) (w : ZMod p → Bool) :
    parityCounts 8 v = parityCounts 8 w ↔ v ∈ views w := by
  apply route_eight hp _ w
  intro t ht _
  obtain ⟨j,rfl⟩ := Binary.multiple (s := s) hg
    (show orderOf (t g) ∣ orderOf (s g) by rw [ord];exact even_order_dvd hp g ht)
  exact Reach.orbit _ j _ (root_order s g) (Binary.period hg s) one (by rwa [ord])

/-- A primitive unsigned pair frequency suffices for odd half-order.
At even half-order also ask for its double. Both tests use the original
pair counts and work against all rivals. -/
theorem primitive_eight (hp : Odd p) (two : pairFourier (ones v) 2 ≠ 0)
    (four : 2 ∣ (p-1)/2 → pairFourier (ones v) 4 ≠ 0) (w : ZMod p → Bool) :
    parityCounts 8 v = parityCounts 8 w ↔ v ∈ views w := by
  by_cases h : (ones v).card ≤ 8
  · exact minority (by decide) (by decide) (.inl h)
  have big : 8 < p := by
    have le : (ones v).card ≤ p := by simpa [ZMod.card] using card_le_univ (ones v)
    omega
  obtain ⟨g,hg⟩ := Binary.generator (G := Steps p)
  have nz (n : ℕ) (hn : 0 < n) (lt : n < p-1) : mode p n ≠ 0 := by
    intro e
    apply mode_pos_nontrivial g hg n hn lt
    rw [e,AddChar.zero_apply]
  let i : Channel p 2 := ⟨[0,1],by simp⟩
  refine full_pair_eight hp g hg (mode_two_order hp g hg) ⟨i,?_⟩ ?_ w
  · exact negative_live 2 (nz 2 (by decide) (by omega)) two
  intro even
  refine ⟨i,?_⟩
  unfold mode
  rw [← mul_smul]
  exact negative_live 4 (nz 4 (by decide) (by omega)) (four even)

assert_kernel_only route_eight
assert_kernel_only route_ten
assert_kernel_only full_pair_eight
assert_kernel_only primitive_eight
#print axioms route_eight
#print axioms route_ten
#print axioms primitive_eight

end
end TetraStereo.Four.Law.Spectral.Split.Fourfold

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

section
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s : AddChar G ℂ} {m : ℕ}

private theorem inverse_ratio (hx : Rational x) (eq : Deck 3 x y) {i : I}
    (ns : coeff x s i ≠ 0) : ratio x y (-s) i * ratio x y s i = 1 := by
  have h := (Wave.base (y := y) i (hx.neg _ _ ns)).mul (Wave.base i ns)
  rw [neg_add_cancel] at h
  exact h.closed eq (by decide)

omit [Fintype G] in
private theorem two_of_mod {a b : ℕ} (kill : m • s = 0)
    (e : a+b ≡ 2 [MOD m]) : a • s + b • s = (2 : ℕ) • s := by
  have ord := addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
  have h := nsmul_eq_nsmul_iff_modEq.mpr (e.of_dvd ord)
  rw [← add_smul,h]

private theorem fourth_cancel {r n a c b : ℂ} (nr : n*r = 1) (ca : c*a = 1)
    (e : r*r*c = b*(n*n)) : r^4 = a*b := by
  calc
    r^4 = r*r*c*(a*(r*r)) := by rw [← mul_assoc,mul_assoc (r*r) c,ca,mul_one]; ring
    _ = b*(n*n)*(a*(r*r)) := by rw [e]
    _ = a*b*((n*r)*(n*r)) := by ring
    _ = a*b := by rw [nr,one_mul,mul_one]

/-- Once the ratio is an m-th root, three units or fewer suffice even
when the doubled mode is absent. -/
theorem three_pair_powers (hx : Rational x) (hy : Rational y) {i : I}
    (ns : coeff x s i ≠ 0) (hm : 0 < m) (kill : m • s = 0)
    (root : ratio x y s i ^ m = 1) (j : ℕ) :
    Wave x y 3 (j • s) (ratio x y s i ^ j) := by
  let r := ratio x y s i
  have unit (u : ℕ) (hu : u.Coprime m) : Wave x y 1 (u • s) (r ^ u) := by
    have live := Binary.survives hx hm kill ns hu
    have w := Wave.base (y := y) i live
    have e := Binary.conjugate hx hy hm kill root (div_mul_cancel₀ _ ns).symm hu
    rw [ratio,e,mul_div_cancel_right₀ _ live] at w
    exact w
  obtain ⟨u,v,hu,hv,he⟩ := two_units m (j/2) hm.ne'
  have W := (unit u hu).mul (unit v hv)
  rw [← add_smul,← pow_add,nsmul_eq_nsmul_iff_modEq.mpr
    (he.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill))] at W
  have h : r^(u+v) = r^(2*(j/2)) := by
    rw [← pow_mod_orderOf r (u+v),← pow_mod_orderOf r (2*(j/2))]
    exact congrArg (fun n : ℕ => r^n) (he.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr root))
  rw [h] at W
  by_cases e : 2 ∣ j
  · rw [Nat.mul_div_cancel' e] at W
    exact Probe.raise W (by decide)
  have V := W.mul (Wave.base i ns)
  change Wave x y 3 _ (r^(2*(j/2))*r) at V
  rw [← succ_nsmul,← pow_succ,show 2*(j/2)+1=j by omega] at V
  exact V
end

variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}
    {s : AddChar (Steps p) ℂ} {m j : ℕ}

/-- Compare three pairs twice against the same fourth-order coefficient.
Only this extra frequency, at an arbitrary odd multiple of three, is needed. -/
theorem fourth_torsion (hp : Odd p) (same : wt v = wt w) (eq : scans 10 v = scans 10 w)
    {i : Channel p 2} (ns : coeff (light 2 v) s i ≠ 0)
    (hm : 0 < m) (kill : m • s = 0) (odd : ¬ 2 ∣ j) (third : 3 ∣ j)
    (tag : Seen v 4 (j • s)) :
    ∃ d : ℕ, 0 < d ∧ ratio (light 2 v) (light 2 w) s i ^ d = 1 := by
  obtain ⟨l,nl⟩ := tag
  have hx := light_rat 2 v
  have hy := light_rat 4 v
  have ev : Even 10 := by decide
  have ub := no_tie hp v
  have deck : Deck 3 (light 2 v) (light 2 w) := light_deck ev (by decide) same ub eq
  obtain ⟨d,hd,good⟩ := Binary.normalize_mode m j hm.ne'
  have hn (r : ℕ) (hr : r.Prime) (h : r ∣ j) : ¬ r ∣ 2 := by
    intro bad
    exact odd (((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp bad) ▸ h)
  obtain ⟨a,ha,ea⟩ := Binary.minus_unit hm.ne' good 2 hn (by
    intro r hr h bad
    have e := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp bad
    exact h (e.symm ▸ third))
  have hb := Binary.plus_unit good 2 hn (fun r hr _ h => hr.ne_one (Nat.eq_one_of_dvd_one h))
  refine Binary.orbit_torsion hx deck ns hm kill (by decide : 2 < 4) ha hb (fun u hu => ?_)
  have ku : m • u • s = 0 := by rw [smul_comm,kill,nsmul_zero]
  have ns' := Binary.survives hx hm kill ns hu
  have na := Binary.survives hx hm ku ns' ha
  have nb := Binary.survives hx hm ku ns' hb
  have nd := Binary.survive_mul hy hm ku (Binary.survive_mul hy hm kill nl hu) hd
  rw [← mul_smul j d] at nd
  have A := two_of_mod ku ea
  have f := Wave.base (y := light 2 w) i ns'
  have g := Wave.base (y := light 2 w) i (hx.neg _ _ ns')
  have X := (f.mul f).mul (Wave.base i (hx.neg _ _ na))
  have Y := (Wave.base i nb).mul (g.mul g)
  rw [← two_nsmul (u • s),← A,show a • u • s + (j*d) • u • s + -(a • u • s) =
    (j*d) • u • s by abel] at X
  rw [show (2+j*d) • u • s + (-(u • s) + -(u • s)) = (j*d) • u • s by
    rw [add_smul,two_nsmul]; abel] at Y
  have Z := Wave.base (y := light 4 w) l (hy.neg _ _ nd)
  have hX := mixed_closed ev same ub eq X Z (by decide)
  have hY := mixed_closed ev same ub eq Y Z (by decide)
  exact fourth_cancel (inverse_ratio hx deck ns') (inverse_ratio hx deck na)
    (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hX) (hX.trans hY.symm))

assert_kernel_only three_pair_powers
assert_kernel_only fourth_torsion

def FourthTest (v : ZMod p → Bool) (s : AddChar (Steps p) ℂ) : Prop :=
  6 ∣ (p-1)/2 → ∃ j : ℕ, ¬ 2 ∣ j ∧ 3 ∣ j ∧ Seen v 4 (j • s)

theorem full_pair_ten_tie (hp : Odd p) (g : Steps p) (hg : Binary.Generated g)
    (ord : orderOf (s g) = (p-1)/2) (one : Seen v 2 s) (test : FourthTest v s)
    (same : wt v = wt w) (eq : scans 10 v = scans 10 w) : v ∈ views w := by
  obtain ⟨i,ns⟩ := one
  have hx := light_rat 2 v
  have hy := light_rat 2 w
  have hm := root_order s g
  have kill := Binary.period hg s
  have ev : Even 10 := by decide
  have ub := no_tie hp v
  have deck : Deck 3 (light 2 v) (light 2 w) := light_deck ev (by decide) same ub eq
  let r := ratio (light 2 v) (light 2 w) s i
  have root : r ^ orderOf (s g) = 1 := by
    by_cases he : 2 ∣ orderOf (s g)
    · obtain ⟨j,ho,ht,tag⟩ : ∃ j : ℕ, ¬ 2 ∣ j ∧ 3 ∣ j ∧ Seen v 4 (j • s) := by
        by_cases h3 : 3 ∣ orderOf (s g)
        · exact test (by omega)
        refine ⟨3,by decide,by decide,⟨i.val,i.property.trans (by decide)⟩,?_⟩
        exact Binary.survives hx hm kill ns (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
      obtain ⟨l,hl,e⟩ := fourth_torsion hp same eq ns hm kill ho ht tag
      exact Binary.even_descend hx hy ns (Nat.mul_pos hl hm) (dvd_mul_left _ l) kill he
        (by rw [pow_mul,show r^l=1 from e,one_pow]) (div_mul_cancel₀ _ ns).symm
    exact Binary.torsion hx hy deck ns hm (Nat.odd_iff.mpr (by omega)) kill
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

theorem full_pair_ten (hp : Odd p) (g : Steps p) (hg : Binary.Generated g)
    (ord : orderOf (s g) = (p-1)/2) (one : Seen v 2 s) (test : FourthTest v s)
    (w : ZMod p → Bool) : parityCounts 10 v = parityCounts 10 w ↔ v ∈ views w := by
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun h => view_eq h _⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 10) eq.symm) with e|e
  · exact full_pair_ten_tie hp g hg ord one test e eq
  have f := full_pair_ten_tie hp g hg ord one test e (eq.trans (view_eq (complement w) _).symm)
  exact cap p _ _ ((view_eq f _).trans (view_eq (complement w) _))

theorem primitive_ten (hp : Odd p) (two : pairFourier (ones v) 2 ≠ 0)
    (test : FourthTest v (mode p 2)) (w : ZMod p → Bool) :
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
  exact full_pair_ten hp g hg (mode_two_order hp g hg) ⟨i,negative_live 2 nz two⟩ test w

assert_kernel_only full_pair_ten
assert_kernel_only primitive_ten
#print axioms primitive_ten

end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
