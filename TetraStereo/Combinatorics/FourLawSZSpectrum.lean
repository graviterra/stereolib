import TetraStereo.Combinatorics.FourLawSZSix
import TetraStereo.Combinatorics.FourLawSZReduceRing

/-! Realize pair detection before reduction. Zero differences are excluded. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Midpoint Reduction Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {X : Finset (ZMod p)}

def liftMode (n : ℕ) (d : Steps p) : directionRing p := ⟨mode p n d,mode_mem n d⟩

def extend (f : Steps p → directionRing p) (x : ZMod p) : directionRing p :=
  if h : x = 0 then 0 else f (Additive.ofMul (Units.mk0 x h))

theorem extend_unit (f : Steps p → directionRing p) (d : Steps p) :
    extend f d.toMul.val = f d := by
  simp [extend,d.toMul.ne_zero]

theorem extend_mul (f : Steps p → directionRing p) (h : ∀ d e, f (d+e) = f d*f e)
    (x y : ZMod p) (ny : y ≠ 0) : extend f (x*y) = extend f x * extend f y := by
  by_cases nx : x = 0
  · simp [nx,extend]
  let d : Steps p := Additive.ofMul (Units.mk0 x nx)
  let e : Steps p := Additive.ofMul (Units.mk0 y ny)
  change extend f (d+e).toMul.val = extend f d.toMul.val * extend f e.toMul.val
  rw [extend_unit,extend_unit,extend_unit,h]

def pairFourier (X : Finset (ZMod p)) (n : ℕ) : ℂ :=
  ∑ d : Steps p, mode p n (-d) * (pairs X d.toMul.val : ℂ)

theorem detector_sum (f : Steps p → directionRing p) :
    detector X (extend f) = ∑ d : Steps p, (pairs X d.toMul.val : directionRing p) * f d := by
  have l := sum_fiberwise_of_maps_to' (g := fun z : ZMod p × ZMod p => z.1-z.2)
    (s := X ×ˢ X) (t := univ) (fun _ _ => mem_univ _) (extend f)
  have a : detector X (extend f) = ∑ d, (pairs X d : directionRing p) * extend f d := by
    simp only [sum_product,sum_const,nsmul_eq_mul] at l
    rw [detector,← l]
    apply sum_congr rfl
    intro d _
    rw [← pair_card,Int.cast_natCast]
  rw [a]
  symm
  refine Fintype.sum_of_injective (fun d : Steps p => d.toMul.val) ?_ _ _ ?_
    (fun d => by rw [extend_unit])
  · intro x y h
    exact Additive.toMul.injective (Units.ext h)
  · intro x nx
    by_cases h : x = 0
    · simp [h,extend]
    exact (nx ⟨Additive.ofMul (Units.mk0 x h),rfl⟩).elim


theorem realized {n : ℕ} (pos : 0 < n) (nz : pairFourier X n ≠ 0) :
    Active X (specialize p) n := by
  let f : Steps p → directionRing p := liftMode n
  let g : Steps p → directionRing p := fun d => f (-d)
  have mul (d e : Steps p) : f (d+e) = f d * f e :=
    Subtype.ext ((mode p n).map_add_eq_mul _ _)
  refine ⟨extend f,extend g,?_,extend_mul f mul,extend_mul g ?_,?_,?_⟩
  · intro t
    by_cases z : t = 0
    · simp [z,extend,zero_pow pos.ne']
    let d : Steps p := Additive.ofMul (Units.mk0 t z)
    change specialize p (extend f d.toMul.val) = d.toMul.val ^ n
    rw [extend_unit]
    exact specialize_mode _ _
  · intro d e
    simp only [g,neg_add,mul]
  · intro t ht
    let d : Steps p := Additive.ofMul (Units.mk0 t ht)
    change extend f d.toMul.val * extend g d.toMul.val = 1
    rw [extend_unit,extend_unit]
    change f d * f (-d) = 1
    rw [← mul,add_neg_cancel]
    exact Subtype.ext (mode p n).map_zero_eq_one
  rw [detector_sum]
  intro h
  apply nz
  have e := congrArg (directionRing p).subtype h
  rw [map_sum,map_zero] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun d _ => ?_
  rw [map_mul,map_intCast,mul_comm]
  rfl

theorem frequency_six (v : ZMod p → Bool) (hp : Odd p) (pr : PairTest v)
    (pos : 0 < (ones v).card) (bound : 2*(ones v).card < p)
    (two : Midpoint.B (ones v) 2 ≠ 0) (four : Midpoint.B (ones v) 4 ≠ 0)
    (six : pairFourier (ones v) 6 ≠ 0)
    (cover : ∀ n, Even n → 8 ≤ n → n ≤ 2*(ones v).card → pairFourier (ones v) n = 0 →
      pairFourier (ones v) (n+2) ≠ 0 ∧ pairFourier (ones v) (n+4) ≠ 0)
    (w : ZMod p → Bool) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  apply neighbor_six hp pr pos bound (specialize p) two four (realized (by decide) six) _ w
  intro n ev lo hi miss
  have h := cover n ev lo hi (not_ne_iff.mp (mt (realized (by omega)) miss))
  exact ⟨realized (by omega) h.1,realized (by omega) h.2⟩

assert_kernel_only realized
assert_kernel_only frequency_six
#print axioms frequency_six
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
