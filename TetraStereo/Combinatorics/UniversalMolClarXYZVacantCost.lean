import TetraStereo.Combinatorics.UniversalMolClarXYZCovered

/-! # Only the vacant branch can increase the total error -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}

theorem outside_cost {f g h : Bits I → ℂ} (p : Bits I → Prop)
    (e : ∀ z, f z + g z = h z) (a : ∀ z, p z → f z = h z)
    (d : part (fun z => ¬p z) f = part p f) :
    mass f ≤ 2 * mass h ∧ mass g ≤ mass h := by
  have b := part_add (fun z => ¬p z) (f := g) (g := f) (h := h)
    (fun z => by rw [add_comm,e])
  have m : part p f = part p h := by
    apply sum_congr rfl
    intro z _
    split
    · rw [a z (by assumption)]
    rfl
  have n : part p g = 0 := by
    apply sum_eq_zero
    intro z _
    split
    · have l := e z
      rw [a z (by assumption),add_eq_left] at l
      rw [l,norm_zero]
    rfl
  constructor <;> linarith only [parts p f,parts p g,parts p h,part_le p h,m,n,d,b]

theorem vacant_cost (A : Pair E → ℂ) (m : Last c S v) (h : c.L b = north (c.R v))
    {d : Pair E} (hd : d ∈ S) (p : Empty d v b) :
    mass (total c (S.filter fun q => Empty q v b) A) ≤ 2 * mass (total c S A) ∧
    mass (total c (S.filter fun q => ¬Empty q v b) A) ≤ mass (total c S A) := by
  have match_at (y : Bits I) (eq : y (.inr v) = y (.inl b)) :
      contribution c S A (fun d => Empty d v b) y = total c S A y := by
    rw [contribution,sum_filter,total]
    apply sum_congr rfl
    intro i _
    have t : right c v = left c b := by rw [left,h,sn,right]
    by_cases n : i.1.val v = b
    · simp [Empty,n,value,blank n eq t]
    by_cases l : i.2.val v = b
    · simp [Empty,l,value,blank l eq t]
    simp [Empty,n,l]
  refine outside_cost (fun z => z (.inr v) = z (.inl b))
    (fun _ => sum_filter_add_sum_filter_not _ _ _) match_at ?_
  refine part_change (flipAt (.inr v)) (fun z => ?_) (fun z => ?_)
  · change _ ↔ turn z (.inr v) (.inr v) = turn z (.inr v) (.inl b)
    simp [turn]
    exact (show ∀ x y : Bool, (¬x = y) ↔ x = !y by decide) _ _
  let f := fun s => rmul c z v ((layer s d).val v)
  have maps : Scales c S (fun d => Empty d v b) (turn z (.inr v)) z (coeff false (f false) (f true)) := by
    intro q hq pq
    have a : q.1.val v = d.1.val v := fixed_at (s := false) m h hq hd pq.1 p.1
    have b' : q.2.val v = d.2.val v := fixed_at (s := true) m h hq hd pq.2 p.2
    exact factor (s := false) (d := q) (at_R z a (off_axis h p.1)) (at_R z b' (off_axis h p.2))
  have n : ∀ s, f s ≠ 0 := fun _ => nz _ _ _ _
  exact (maps.norm_eq (coeff_ne (n false) (n true) _) A).symm

assert_kernel_only vacant_cost
end
end TetraStereo.Clar.XYZ
