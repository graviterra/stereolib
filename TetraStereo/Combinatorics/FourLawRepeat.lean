import TetraStereo.Combinatorics.FourLawCutoff

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

variable {m : ℕ} [NeZero m] {x y : ZMod m → Bool}

private theorem indices (f : ZMod n → ℝ) : ∑ i, f i = ∑ j ∈ range n, f j := by
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ e => ZMod.val_injective n e) ?_ (fun i _ => by simp)
  exact fun j hj => ⟨j,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩

omit [NeZero m] in
private theorem blocks (f : ZMod m → ℝ) (t : ℕ) :
    ∑ j ∈ range (t*m), f j = t * ∑ j ∈ range m, f j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp

private theorem cover (h : m ∣ n) {t : ℕ} (e : n = t*m) (f : ZMod m → ℝ) :
    ∑ j, f (ZMod.castHom h (ZMod m) j) = t * ∑ i, f i := by
  rw [indices, indices f]
  simp only [map_natCast]
  rw [e, blocks]

omit [NeZero n] in
theorem onto (h : m ∣ n) : Function.Surjective (ZMod.castHom h (ZMod m)) :=
  fun j => ⟨j.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩

theorem repeat_scan (h : m ∣ n) {t : ℕ} (e : n = t*m)
    (u : ZMod m → Bool) (xs : List (ZMod n)) :
    scan xs (u ∘ ZMod.castHom h (ZMod m)) =
      (t:ℝ) * (t * scan (xs.map (ZMod.castHom h (ZMod m))) u) := by
  let π := ZMod.castHom h (ZMod m)
  let f := fun d a : ZMod m => product (xs.map π) (step a d u)
  have a (d b : ZMod n) : product xs (step b d (u ∘ π)) = f (π d) (π b) := by
    unfold f
    rw [prod_map]
    congr 1
    funext i
    simp only [step, Function.comp_apply,map_add,map_mul]
  have col (d : ZMod n) : ∑ b, f (π d) (π b) = (t:ℝ) * ∑ b, f (π d) b := cover h e _
  have row' : ∑ d, ∑ b, f (π d) b = (t:ℝ) * ∑ d, ∑ b, f d b :=
    cover h e (fun d => ∑ b, f d b)
  change (∑ d, ∑ b, product xs (step b d (u ∘ π))) = _
  simp only [a,col,← mul_sum,row']
  rfl

theorem repeat_iff (h : m ∣ n) : scans k (x ∘ ZMod.castHom h (ZMod m)) =
    scans k (y ∘ ZMod.castHom h (ZMod m)) ↔ scans k x = scans k y := by
  have h₀ := h
  obtain ⟨t,e⟩ := h₀
  rw [mul_comm] at e
  have tp : 0 < t := Nat.pos_of_ne_zero fun z =>
    NeZero.ne n (by rw [e,z,zero_mul])
  have tn : (t:ℝ) ≠ 0 := by positivity
  let π := ZMod.castHom h (ZMod m)
  constructor
  · intro eq
    funext s
    choose g hg using onto h
    have z := congrFun eq (⟨s.val.map g, by simpa only [List.length_map] using s.property⟩ :
      Offsets n k)
    have a : (s.val.map g).map π = s.val := by simp [List.map_map,Function.comp_def,π,hg]
    change scan (s.val.map g) (x ∘ π) = scan (s.val.map g) (y ∘ π) at z
    rw [repeat_scan h e,repeat_scan h e,mul_right_inj' tn,mul_right_inj' tn,a] at z
    exact z
  intro eq
  funext s
  unfold scans
  rw [repeat_scan h e,repeat_scan h e]
  exact congrArg (fun r : ℝ => t * (t * r)) (congrFun eq
    ⟨s.val.map π, by simpa only [List.length_map] using s.property⟩)

theorem divides (h : m ∣ n) : orderAt m ≤ orderAt n := by
  apply cutoff.mpr
  intro u v eq
  have r := (cutoff (n := n)).mp le_rfl
  have a := r _ _ ((repeat_iff h).mpr eq)
  exact cap m u v ((repeat_iff h).mp (view_eq a _))

assert_kernel_only repeat_iff
assert_kernel_only divides

end Law

end
end TetraStereo.Four
