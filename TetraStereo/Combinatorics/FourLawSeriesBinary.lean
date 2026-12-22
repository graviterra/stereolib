import TetraStereo.Combinatorics.FourLawPrimeEvidence
import TetraStereo.Combinatorics.FourLawSZShiftNewton

/-! The translated binary constraint. An indicator with the specified
power-sum gaps is constant on every coset of the twelfth roots of unity. -/
namespace TetraStereo.Four.Series
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime]

private theorem quartic (I : Finset ℕ) (q : ℕ → ZMod p) (r : ℕ → ℕ)
    (sparse : ∀ i ∈ I, 4 < r i % 12 → q i = 0) :
    ∃ l a b c d : ZMod p, ∀ y : ZMod p, y^12 = 1 →
      (∑ i ∈ I, q i * y^(r i)) = l + a*y + b*y^2 + c*y^3 + d*y^4 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,0,0,0,0,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨l,a,b,c,d,poly⟩ := ih (fun j hj => sparse j (mem_insert_of_mem hj))
    by_cases big : 4 < r i % 12
    · refine ⟨l,a,b,c,d,fun y hy => ?_⟩
      rw [sum_insert hi,sparse i (mem_insert_self _ _) big,zero_mul,zero_add,poly y hy]
    have reduce (y : ZMod p) (hy : y^12 = 1) :
        (∑ j ∈ insert i I, q j * y^(r j)) =
        q i * y^(r i % 12) + (l + a*y + b*y^2 + c*y^3 + d*y^4) := by
      rw [sum_insert hi,poly y hy]
      have h : y^(r i % 12) = y^(r i) := by
        conv_rhs => rw [← Nat.mod_add_div (r i) 12,pow_add,pow_mul,hy,one_pow,mul_one]
      rw [h]
    rcases (show r i % 12=0 ∨ r i % 12=1 ∨ r i % 12=2 ∨ r i % 12=3 ∨ r i % 12=4 by omega)
      with e|e|e|e|e
    · exact ⟨l+q i,a,b,c,d,fun y hy => by rw [reduce y hy,e]; ring⟩
    · exact ⟨l,a+q i,b,c,d,fun y hy => by rw [reduce y hy,e]; ring⟩
    · exact ⟨l,a,b+q i,c,d,fun y hy => by rw [reduce y hy,e]; ring⟩
    · exact ⟨l,a,b,c+q i,d,fun y hy => by rw [reduce y hy,e]; ring⟩
    · exact ⟨l,a,b,c,d+q i,fun y hy => by rw [reduce y hy,e]; ring⟩

private theorem on_orbit (s : Finset (ZMod p)) (x y : ZMod p) :
    y^2 * (if x*y ∈ s then (1:ZMod p) else 0) =
      (s.card : ZMod p)*y^2 - ∑ n ∈ range p,
        (Midpoint.S s n * (-x)^(p-1-n) * ((p-1).choose n : ZMod p)) * y^(p-1-n+2) := by
  have h : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have test : (if x*y ∈ s then (1:ZMod p) else 0) =
      (s.card : ZMod p) - ∑ a ∈ s, (a-x*y)^(p-1) := by
    rw [show (s.card : ZMod p) = ∑ _a ∈ s, (1:ZMod p) by simp,← sum_sub_distrib]
    symm
    calc
      _ = ∑ a ∈ s, if a = x*y then (1:ZMod p) else 0 := by
        refine sum_congr rfl fun a _ => ?_
        by_cases z : a = x*y
        · simp [z,zero_pow h.ne']
        rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr z),if_neg z,sub_self]
      _ = _ := by simp
  rw [test,mul_sub,mul_comm _ (s.card : ZMod p)]
  congr 1
  simp only [sub_eq_add_neg,← neg_mul,add_pow,Midpoint.S,sum_mul,mul_sum,
    show p-1+1 = p by omega]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun a _ => ?_
  rw [pow_add,mul_pow]
  ring

/-- The multiplicative Fourier support has width at most two on each
twelve-cycle. Binary values force invariance, hence zero first power sum. -/
theorem binary (s : Finset (ZMod p)) (twelve : 12 ∣ p-1)
    (gap : ∀ n : ℕ, n ≤ p-4 → 2 < n%12 → Midpoint.S s n = 0) :
    Midpoint.S s 1 = 0 := by
  have hn : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  haveI : NeZero (p-1) := ⟨hn.ne'⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at hg
  have hG : IsPrimitiveRoot g.val (p-1) :=
    IsPrimitiveRoot.iff_orderOf.mpr (by rw [orderOf_units,hg])
  obtain ⟨m,hm⟩ := twelve
  let w := g.val^m
  have hw : IsPrimitiveRoot w 12 := hG.pow hn (hm.trans (Nat.mul_comm _ _))
  have stable (x : ZMod p) : x*w ∈ s ↔ x ∈ s := by
    let q := fun n => Midpoint.S s n * (-x)^(p-1-n) * ((p-1).choose n : ZMod p)
    let r := fun n => p-1-n+2
    have sparse : ∀ i ∈ range p, 4 < r i % 12 → q i = 0 := by
      intro i hi big
      rw [mem_range] at hi
      dsimp only [r] at big
      have z := gap i (by omega) (by omega)
      simp [q,z]
    obtain ⟨l,a,b,c,d,poly⟩ := quartic (range p) q r sparse
    let f := fun i : ℕ => if x*w^i ∈ s then (1:ZMod p) else 0
    have spectrum (i : ℕ) (_hi : i < 12) :
        (w^i)^2*f i = (-l) + (-a)*(w^i) + ((s.card : ZMod p)-b)*(w^i)^2 +
          (-c)*(w^i)^3 + (-d)*(w^i)^4 := by
      have e := poly (w^i) (by rw [← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow])
      unfold f
      rw [on_orbit]
      dsimp only [q,r] at e
      rw [e]
      ring
    have bits (i : ℕ) (_hi : i < 12) : f i = 0 ∨ f i = 1 := by
      unfold f
      split <;> simp
    have e : f 1 = f 0 := by
      rcases PrimeEvidence.coset_constant w hw f _ _ _ _ _ spectrum bits with z|z <;>
        rw [z 1 (by decide),z 0 (by decide)]
    simp only [f,pow_one,pow_zero,mul_one] at e
    by_cases a : x*w ∈ s <;> by_cases b : x ∈ s <;> simp_all
  have nz := hw.ne_zero (by decide)
  have inj : Function.Injective (fun x => x*w) := fun _ _ e => mul_right_cancel₀ nz e
  have eq : s.image (fun x => x*w) = s := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective s inj).ge
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (stable x).mpr hx
  have mult : (∑ x ∈ s, x)*w = ∑ x ∈ s, x := by
    rw [sum_mul,← sum_image (s := s) (f := fun x => x) inj.injOn,eq]
  simp only [Midpoint.S,pow_one]
  exact (mul_eq_zero.mp (show (∑ x ∈ s, x)*(w-1) = 0 by rw [mul_sub,mult,mul_one,sub_self])).resolve_right
    (sub_ne_zero.mpr (hw.ne_one (by decide)))

assert_kernel_only binary
#print axioms binary
end
end TetraStereo.Four.Series
