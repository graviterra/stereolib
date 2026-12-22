import TetraStereo.Combinatorics.FourLawSZMixed
import TetraStereo.Combinatorics.FourLawQCompose

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {G I : Type} [AddCommGroup G] [Fintype G] {x y : G → I → ℂ}
  {s t r : AddChar G ℂ} {m a : ℕ} {c : ℂ}

theorem cross_start [IsAddCyclic G] (card : Fintype.card G = 2^a*m) (odd : Odd m)
    (z : G) (hz : z+z=0) (ht : t z = -1) (hs : s z = 1) (sum : t+r=s)
    (hx : Rational x) (eq : Deck 4 x y) (i j k : I)
    (nt : coeff x t i ≠ 0) (nr : coeff x r j ≠ 0) (ns : coeff x s k ≠ 0)
    (pw : Powers x y (m • s) c) :
    Wave x y 2 ((m+1) • s) (c * ratio x y s k) := by
  obtain ⟨u,co,e⟩ := shift card odd z hz ht hs
  have nu := hx.unit t i co nt
  rw [e] at nu
  have p := pw 1
  rw [one_smul,pow_one] at p
  have b := Wave.base (y := y) i nt
  have d := Wave.base (y := y) i nu
  have f := Wave.base (y := y) j nr
  have e₁ := (b.mul p).compare d (Wave.base i (hx.neg _ _ nu)) eq (by decide) (by decide)
  have bf := b.mul f
  rw [sum] at bf
  have e₂ := bf.compare (Wave.base k ns) (Wave.base k (hx.neg _ _ ns)) eq (by decide) (by decide)
  have out := d.mul f
  rw [← e₁,mul_comm _ c,mul_assoc,e₂,add_comm t,add_assoc,sum,← succ_nsmul] at out
  exact out

theorem solve (card : Fintype.card G = 2^a*m) (odd : Odd m) (hx : Rational x)
    (hy : Rational y) (eq : Deck 4 x y) (u : G)
    (hu : ∀ s : AddChar G ℂ, ∀ c : ℂ, Powers x y s c → s u = c)
    (j : I) (pw : Powers x y (m • s) c)
    (start : coeff x s j ≠ 0 → Wave x y 2 ((m+1) • s) (c * ratio x y s j)) :
    coeff y s j = s u * coeff x s j := by
  by_cases h : coeff x s j ≠ 0
  · have f := hu _ _ pw
    have g := hu _ _ (bridge card odd hx eq j h pw (start h))
    rw [succ_nsmul,AddChar.add_apply,f] at g
    have r := mul_left_cancel₀ (show c ≠ 0 from f ▸ clean _ _) g
    rw [r,ratio,div_mul_cancel₀ _ h]
  have e := eq.relation [(s,j),(-s,j)] (by simp) (by simp [modes])
  rw [not_ne_iff] at h
  simp [spectrum,h] at e
  rw [h,mul_zero]
  by_contra b
  exact hy.neg _ _ b (e.resolve_left b)

section
variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}
    {q : AddChar (Steps p) ℂ}

def wider (i : Channel p 2) : Channel p 3 := ⟨i.val,i.property.trans (by decide)⟩

theorem pair_start (hp : Odd p) (same : wt v = wt w)
    (eq : scans 12 v = scans 12 w) (odd : Odd m)
    (i : Channel p 2) (ns : coeff (light 3 v) q (wider i) ≠ 0)
    (pw : Powers (light 3 v) (light 3 w) (m • q) c) :
    Wave (light 3 v) (light 3 w) 2 ((m+1) • q) (c * ratio (light 3 v) (light 3 w) q (wider i)) := by
  have n : coeff (light 2 v) q i ≠ 0 := ns
  have hx := light_rat 2 v
  have ub := no_tie hp v
  have ev : Even 12 := by decide
  have d : Deck 6 (light 2 v) (light 2 w) := light_deck ev (by decide) same ub eq
  have back := hx.neg q i n
  have p1 := pw 1
  rw [one_smul,pow_one] at p1
  have b := Wave.all hx d le_rfl i back m
  have nsmul_neg (k : ℕ) : k • (-q) = -(k • q) := by
    induction k with
    | zero => rw [zero_nsmul,zero_nsmul]; exact (neg_eq_of_add_eq_zero_left (zero_add (0 : AddChar (Steps p) ℂ))).symm
    | succ k ih => rw [succ_nsmul,succ_nsmul,ih];abel
  rw [nsmul_neg] at b
  have e₁ := mixed_closed ev same ub eq p1 b (by decide)
  have e₂ := mixed_closed ev same ub eq (Wave.base i n) (Wave.base i back) (by decide)
  obtain ⟨j,hj⟩ : ∃ j, 2*j=m+1 := by obtain ⟨k,hk⟩ := odd;exact ⟨k+1,by omega⟩
  obtain ⟨e,f⟩ := Wave.even (y := light 3 w) (light_rat 3 v) (wider i) ns j
  have a := Wave.pair hx d le_rfl i back j
  rw [hj] at f
  rw [hj,nsmul_neg] at a
  have e₃ := mixed_closed ev same ub eq f a (by decide)
  have h : e = c * ratio (light 2 v) (light 2 w) q i := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e₃)
    rw [e₃,pow_succ,mul_mul_mul_comm,e₁,e₂,one_mul]
  rw [h] at f
  exact f

theorem ten (hp : Odd p) (ho : Odd ((p-1)/2))
    (shape : (∃ q a : ℕ, q.Prime ∧ (p-1)/2 = q^a) ∨
             (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ (p-1)/2 = q*r)) :
    orderAt p ≤ 10 := by
  apply Fold.compose (b := 3) hp _ (by decide) (by decide) (by decide)
  intro I x y hx hy eq
  obtain ⟨g,hg⟩ := Binary.generator (G := Fold.Half p)
  have div (n : ℕ) (hn : Binary.Orders x g n) : n ∣ (p-1)/2 := by
    obtain ⟨s,i,nz,rfl⟩ := hn
    rw [← Fold.size hp,orderOf_dvd_iff_pow_eq_one,← s.map_nsmul_eq_pow,card_nsmul_eq_zero]
    simp
  exact Binary.align hg hx hy eq (fun n hn => Odd.of_dvd_nat ho (div n hn)) (Binary.shaped div shape)
end
assert_kernel_only ten
assert_kernel_only pair_start
assert_kernel_only cross_start
assert_kernel_only solve
#print axioms ten
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
