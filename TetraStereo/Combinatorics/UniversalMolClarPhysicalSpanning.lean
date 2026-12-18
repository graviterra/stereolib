import TetraStereo.Combinatorics.UniversalMolClarPhysicalStarJoint

/-! # Spanning transition loops have exactly two common strings

Every two spectator sites have fixed relative parity on a
nonempty twisted support. A four-site probe separates exactly
when this parity differs between the two twisted supports.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop} {P Q R S : Drawing E}
  {i j a b : Sites I} {x y : Bits I}

theorem across (h : Spanning P Q) (a b : Sites I) : joined P Q a b := by
  intro d t
  have e (k : I) : d (.inl k) = d (.inr (P.val.symm k)) := by
    simpa using t.1 (P.val.symm k)
  cases a <;> cases b <;> (try simp only [e]) <;> exact h.flat t.1 t.2 _ _

def twoWords (I : Type*) (b : Bool) : Bits I := Sum.elim (fun _ => b) (fun _ => !b)

theorem uniform (h : Spanning P Q) (g : flat P Q (Bonds.flipped x)) (a : I) :
    twoWords I (x (.inl a)) = x := by
  funext k
  have e := across h (.inl a) k _ g
  cases k with
  | inl k => exact e
  | inr k =>
    change x (.inl a) = !(x (.inr k)) at e
    change (!(x (.inl a))) = x (.inr k)
    rw [e,Bool.not_not]

variable [Fintype I] [DecidableEq I]

theorem spanning_count (h : Spanning P Q) (a : I) : Star.count P.val Q.val = 2 := by
  rw [Star.count,←show Fintype.card Bool = 2 by decide,←card_univ]
  symm
  refine card_bij (fun b _ => twoWords I b) ?_ ?_ ?_
  · intro b _
    exact mem_filter.mpr ⟨mem_univ _,fun _ => (Bool.not_not _).symm,fun _ => (Bool.not_not _).symm⟩
  · intro b _ c _ e
    exact congrFun e (.inl a)
  intro x m
  exact ⟨x (.inl a),mem_univ _,uniform h (mem_filter.mp m).2 a⟩

theorem spanning_overlap (h : Spanning P Q) (a : I) :
    Star.overlap P.val Q.val = 2/2^Fintype.card I := by
  rw [Star.overlap_count,spanning_count h a]
  norm_num

theorem spanning_pulse (f : collision P Q R S) (h : Spanning P Q)
    (p : outside i j a) (q : outside i j b) (n : a ≠ b)
    (u : Twist P Q i j x) (v : Twist R S i j y) :
    ‖contrast (ray P Q R S) (ray R S P Q) (matrix (pulse i j a b))‖ =
      if moves x y a = moves x y b then 0 else 2 * Star.overlap P.val Q.val := by
  split
  next e =>
    have s := across h a b
    rw [ray,ray,transition _ _ _ _ _ (xz_symmetric (pulse_real _ _ _ _)),
      pulse_transition p q n s u,pulse_transition p q n (f.join s) v,
      f.bare,colour_eq e,sub_self,norm_zero]
  next k => exact pulse_effect f p q n (across h a b) u v k

theorem spanning_setting (f : collision P Q R S) (g : Spanning P Q) (h : i ≠ j)
    (u : Twist P Q i j x) (v : Twist R S i j y) :
    variation (ray P Q R S) (ray R S P Q) (xmask i j) ≠ 0 ↔
      ∃ a b, outside i j a ∧ outside i j b ∧ moves x y a ≠ moves x y b := by
  constructor
  · intro k
    obtain ⟨a,b,p,q,n,_,t⟩ := f.saturates h k
    refine ⟨a,b,p,q,fun e => ?_⟩
    rw [spanning_pulse f g p q n u v,if_pos e] at t
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (Star.overlap_pos _ _)).ne t
  · rintro ⟨a,b,p,q,k⟩ e
    have n : a ≠ b := fun h => k (congrArg _ h)
    have t := (pulse_observed i j a b).variation (ray P Q R S) (ray R S P Q)
    rw [spanning_pulse f g p q n u v,if_neg k,e,mul_zero] at t
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (Star.overlap_pos _ _)).not_ge t

assert_kernel_only across
assert_kernel_only spanning_count
assert_kernel_only spanning_overlap
assert_kernel_only spanning_pulse
assert_kernel_only spanning_setting
end
end TetraStereo.Clar.Physical
