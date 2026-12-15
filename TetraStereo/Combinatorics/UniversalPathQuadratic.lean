import TetraStereo.Combinatorics.UniversalPathStep

/-!
# Two possible squared distances across a measured triangle

All coefficients come from measured entries. The equations hold for
every real placement, whether the heights are zero, rational, or
irrational. A second triangle with a different center eliminates the
square, giving a single rational candidate.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open HexagonStrip Atlas

structure Triangle (I : Type) where
  a : I
  b : I
  c : I
  deriving Repr, DecidableEq

structure Roots where
  center : ℚ
  spread : ℚ
  deriving Repr, DecidableEq

def Roots.Holds (r : Roots) (t : ℝ) := (t - r.center)^2 = (r.spread:ℝ)

def Roots.meet (r s : Roots) :=
  (r.center^2 - r.spread - (s.center^2 - s.spread)) / (2*(r.center - s.center))

theorem Roots.meet_eq {r s : Roots} {t : ℝ} (a : r.Holds t) (b : s.Holds t)
    (ne : r.center ≠ s.center) : (r.meet s : ℝ) = t := by
  have nz : (r.center:ℝ) ≠ s.center := by exact_mod_cast ne
  unfold meet
  push_cast
  rw [div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr nz))]
  unfold Holds at a b
  linear_combination a - b

theorem Roots.two {r : Roots} {t : ℝ} (a : r.Holds t) {d : ℚ}
    (eq : (d - r.center)^2 = r.spread) :
    t = (d:ℝ) ∨ t = ((2*r.center - d : ℚ) : ℝ) := by
  have second : ((d:ℝ) - r.center)^2 = r.spread := by exact_mod_cast eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (a.trans second.symm) with e|e
  · left
    linarith
  right
  push_cast
  linarith

namespace Triangle
variable {I : Type} (u : Triangle I) (x y : I)

def sites := [u.a,u.b,u.c]
def tip (i : I) : Four I := ⟨u.a,u.b,u.c,i⟩

def coeff {K : Type} [Field K] (D : I → I → K) :=
  let g := scalar D u.a u.a
  g u.b u.b * g u.c u.c - g u.b u.c * g u.c u.b

def roots (D : I → I → ℚ) : Roots :=
  let l := u.tip x
  let r := u.tip y
  let c := u.coeff D
  ⟨D x y + 2 * mixed l r D / c,
    4 * mixed l l D * mixed r r D / c^2⟩

def ready (O : Observations I) :=
  let f := fun k : Four I => k.sites.all fun i => k.sites.all fun j => (O i j).isSome
  f (u.tip x) && f (u.tip y) && decide (u.coeff (zeroFill O) ≠ 0)

variable {p : I → V} {D : I → I → ℝ}

def On (p : I → V) (D : I → I → ℝ) (z : I) :=
  ∀ i ∈ (u.tip z).sites, ∀ j ∈ (u.tip z).sites, Exact p D i j

private theorem delta (l : u.On p D x) (r : u.On p D y) :
    2 * (u.tip x).vol p * (u.tip y).vol p =
      2 * mixed (u.tip x) (u.tip y) D +
      u.coeff D * (D x y - ‖p x-p y‖^2) := by
  let g := scalar D u.a u.a
  have dots (z : I) (h : u.On p D z) (i) (hi : i ∈ (u.tip z).sites)
      (j) (hj : j ∈ (u.tip z).sites) :
      g i j = inner ℝ (p i-p u.a) (p j-p u.a) :=
    scalar_exact (h i hi _ List.mem_cons_self) (h _ List.mem_cons_self j hj)
      (h _ List.mem_cons_self _ List.mem_cons_self) (h i hi j hj)
  have b (z) : u.b ∈ (u.tip z).sites := by simp [tip,Four.sites]
  have c (z) : u.c ∈ (u.tip z).sites := by simp [tip,Four.sites]
  have d (z) : z ∈ (u.tip z).sites := by simp [tip,Four.sites]
  have last : inner ℝ (p x-p u.a) (p y-p u.a) = g x y + (D x y - ‖p x-p y‖^2)/2 := by
    have xx := l x (d _) _ List.mem_cons_self
    have ya := r _ List.mem_cons_self y (d _)
    have aa := r _ List.mem_cons_self _ List.mem_cons_self
    unfold Exact at xx ya aa
    dsimp only [tip] at xx ya aa
    simp only [g,scalar,xx,ya,aa,norm_sub_sq_real,inner_sub_left,inner_sub_right]
    ring
  rw [mul_assoc 2,Four.vol,Four.vol,HexagonOrbit.mixed_gram]
  dsimp only [tip,mixed,coeff]
  rw [last,← dots x l _ (b _) _ (b _),← dots x l _ (b _) _ (c _),
    ← dots x l _ (c _) _ (b _),← dots x l _ (c _) _ (c _),
    ← dots x l _ (d _) _ (b _),← dots x l _ (d _) _ (c _),
    ← dots y r _ (b _) _ (d _),← dots y r _ (c _) _ (d _)]
  unfold g
  ring

private theorem finish {a b c m t d : ℝ} (nz : c ≠ 0)
    (e : 2*a*b = 2*m + c*(d-t)) :
    (t - (d + 2*m/c))^2 = 4*(a*a)*(b*b)/c^2 := by
  have diff : t - (d + 2*m/c) = -(2*a*b)/c := by
    field_simp
    linarith
  rw [diff,div_pow]
  ring

theorem roots_hold {O : Observations I} (h : Instruction.Reads p O)
    (ok : u.ready x y O = true) : (u.roots x y (zeroFill O)).Holds (‖p x-p y‖^2) := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  let D := zeroFill O
  have onSite (z) (zok : ∀ i ∈ (u.tip z).sites, ∀ j ∈ (u.tip z).sites, Present O i j) :
      u.On p (liftQ D) z := by
    intro i hi j hj
    obtain ⟨e,eq⟩ := Option.isSome_iff_exists.mp (zok _ hi _ hj)
    simp only [Exact,liftQ,D,zeroFill,eq,Option.getD_some,h i j e eq]
  have l := onSite x ok.1.1
  have r := onSite y ok.1.2
  have cast : u.coeff (liftQ D) = ((u.coeff D : ℚ):ℝ) := by simp [coeff,scalar,liftQ]
  have nz : u.coeff (liftQ D) ≠ 0 := by rw [cast]; exact_mod_cast ok.2
  have e := finish nz (u.delta x y l r)
  rw [← mixed_exact _ _ l,← mixed_exact _ _ r] at e
  simp only [cast,mixed_cast] at e
  simpa only [Roots.Holds,roots,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    Rat.cast_ofNat] using e

assert_kernel_only roots_hold
end Triangle
assert_kernel_only Roots.meet_eq
assert_kernel_only Roots.two
end TetraStereo.Combinatorics.UniversalStereo.Path
