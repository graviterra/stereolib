import TetraStereo.Combinatorics.FourLawRingCube

/-! A missing odd multiple of three would force a quarter-turn period
of the ordinary signed pair profile. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool} {g : Steps p}

variable {a b : Steps p}

private theorem reflect {x y z u v w : ℂ} (e : x+u = y+v) (f : y+v = z+w)
    (m : u+v+w = x+y+z) (t : u*v*w = x*y*z) : x=u ∨ y=v ∨ z=w := by
  let l := (x+u)/2
  have hx : l-(x-l) = u := by unfold l; ring
  have hy : l-(y-l) = v := by unfold l; linear_combination e
  have hz : l-(z-l) = w := by unfold l; linear_combination e+f
  have s : (x-l)+(y-l)+(z-l) = 0 := by unfold l;linear_combination -e-f/2-m/2
  have r := PrimeEvidence.equilateral (by norm_num : (2:ℂ) ≠ 0) l _ _ _ s (by
    rw [hx,hy,hz,add_sub_cancel,add_sub_cancel,add_sub_cancel,t])
  rcases r with r|r|r
  · left; linear_combination 2*r+hx
  · right; left; linear_combination 2*r+hy
  · right; right; linear_combination 2*r+hz

theorem match_one (hp : Odd p) (hg : Binary.Generated g)
    (dvd : 12 ∣ p-1) (two : pairFourier (ones v) 2 ≠ 0) (q : Quiet v)
    (ha : orderOf a.toMul = 3) (hb : orderOf b.toMul = 4)
    (odd : ∀ n, Odd n → 3 ∣ n → ¬ Live v (mode p n))
    (s : Char p) : ∃ d, power v s d = power v s (b+d) := by
  let f := power v s
  have e (d : Steps p) : f d + f (b+d) = f (a+d) + f (b+(a+d)) := by
    simp only [f,pair,← sum_add_distrib,← mul_add,plate hp hg dvd two q ha hb]
  have l : Only v 3 f := pair_only v s
  have m := transfer hg ha hb q ((l.add (l.slide a)).add ((l.slide a).slide a)) odd
    (fun d => by rw [cycle ha];ring) 0
  rw [add_left_comm a b 0,add_left_comm a b (a+0)] at m
  rcases reflect (e 0) (e (a+0)) m (product_turn hg ha hb q odd s 0) with h|h|h
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩

theorem all_offsets {s : Char p} (ns : s ≠ 0) {d : Steps p}
    (e : power v s d = power v s (b+d)) : ∀ i, profile v d i = profile v (b+d) i := by
  let X := fun i (_ : Unit) => profile v d i - profile v (b+d) i
  have rat : Rational X := by
    intro i _
    obtain ⟨r,hr⟩ := Binary.profile_rat v d i
    obtain ⟨t,ht⟩ := Binary.profile_rat v (b+d) i
    exact ⟨r-t,by simp only [X,hr,ht,Rat.cast_sub]⟩
  have z : coeff X s () = 0 := by
    simp only [coeff,X,mul_sub,sum_sub_distrib,← pair,e,sub_self]
  have zero : coeff X 0 () = 0 := by
    have h (r : Steps p) : amp v 0 (r+d) = amp v 0 d := by rw [phase,nsmul_zero]
    simp only [coeff,X,mul_sub,sum_sub_distrib,← pair,power,neg_zero,h,sub_self]
  have eq : X = fun _ _ => 0 := by
    apply separate
    intro t i
    rw [show coeff (fun _ (_ : Unit) => (0:ℂ)) t i = 0 by simp [coeff]]
    by_cases nt : t = 0
    · subst t;exact zero
    obtain ⟨j,hj,rfl⟩ := Fold.generate (by rw [ZMod.card];exact Fact.out) t s nt ns
    exact by_contra fun nz => rat.unit _ i hj nz z
  exact fun i => sub_eq_zero.mp (congrFun (congrFun eq i) ())

theorem exists_turn (hg : Binary.Generated g) {m : ℕ} (dm : m ∣ p-1) :
    ∃ a : Steps p, orderOf a.toMul = m := by
  have pos : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  obtain ⟨k,hk⟩ := dm
  refine ⟨k • g,?_⟩
  rw [toMul_nsmul,orderOf_pow,generator_order g hg,hk,Nat.gcd_eq_right (dvd_mul_left _ _),
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by intro z;rw [z,mul_zero] at hk;omega))]

theorem equilateral (hp : Odd p) (dvd : 12 ∣ p-1) (two : pairFourier (ones v) 2 ≠ 0)
    (q : Quiet v) : ∃ n, Odd n ∧ 3 ∣ n ∧ Live v (mode p n) := by
  by_contra! odd
  obtain ⟨g,hg⟩ := Binary.generator (G := Steps p)
  obtain ⟨a,ha⟩ := exists_turn hg (show 3 ∣ p-1 by omega)
  obtain ⟨b,hb⟩ := exists_turn hg (show 4 ∣ p-1 by omega)
  let s : Char p := AddChar.zmodAddEquiv 1
  have ns : s ≠ 0 := (map_ne_zero_iff AddChar.zmodAddEquiv AddChar.zmodAddEquiv.injective).mpr one_ne_zero
  obtain ⟨d,e⟩ := match_one hp hg dvd two q ha hb odd s
  have agree := all_offsets ns e
  have inv (r : Steps p) : profile v (b+r) 1 = profile v r 1 := by
    obtain ⟨u,rfl⟩ : ∃ u, r = u+d := ⟨r-d, by abel⟩
    rw [add_left_comm b u]
    exact ((orbit v u.toMul (b+d)).symm.trans (agree _).symm).trans (orbit v u.toMul d)
  have kill := period (f := fun d => profile v d 1) inv
    (s:=mode p 2) (at_two dvd two)
  rw [mode_trivial,← orderOf_dvd_iff_pow_eq_one,hb] at kill
  omega

assert_kernel_only equilateral
#print axioms equilateral
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
