import TetraStereo.Combinatorics.UniversalMolClarXYZPaired

/-! # The error grows by at most a factor of two per split -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}
variable {w : I}

theorem half {p q : ℂ} (h : ‖p+q‖ ≤ ε) (g : ‖q‖ ≤ ε) : ‖p‖ ≤ 2*ε := by
  have k := (norm_sub_le (p+q) q).trans (add_le_add h g)
  rwa [add_sub_cancel_right,←two_mul] at k

theorem Top.sheltered (k : Top c S v u a b) (h : West c S v a w)
    (g : Covered c S) (r : Within c S A ε) (z : Bits I) : ‖double c S A v b z‖ ≤ ε := by
  by_cases e : z (.inl a) = z (.inr u)
  · exact (k.estimate g r e).1
  have t : turn z (.inl a) (.inl a) = turn z (.inl a) (.inr u) := by
    simp [turn]
    exact (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ e
  have f := (k.estimate g r t).1
  rw [double,(h.full k.toRim z).eq A,one_mul] at f
  exact f

theorem Top.bounded (k : Top c S v u a b) (g : Covered c S) (r : Within c S A ε)
    (z : Bits I) : ‖double c S A v b z‖ ≤ 2*ε ∧
    ∀ s, ‖single c S A v b s z‖ ≤ 2*ε := by
  have e (x) : ‖bothSum c S A v b x + double c S A v b x‖ ≤ ε := by
    rw [pieces k.toRim g]; exact r x
  have m : ε ≤ 2*ε := by linarith [(norm_nonneg _).trans (r z)]
  obtain ⟨w,h⟩|⟨t,h⟩ := k.toRim.alternative g
  · have l (x) := half (e x) (k.sheltered h g r x)
    obtain ⟨q,nq,o⟩ := h.opposite k.toRim g z
    exact ⟨(k.sheltered h g r z).trans m,each_single (l z) ((o.difference nq A) ▸ l _)⟩
  obtain ⟨p,q⟩ := k.across g h r z
  exact ⟨half (by rw [add_comm];exact e z) p,fun s => (each_single p q s).trans m⟩

theorem empty_bound (r : Within c S A ε) (m : Last c S v) (h : c.L b = north (c.R v))
    {d : Pair E} (hd : d ∈ S) (p : Empty d v b) (z : Bits I) :
    ‖contribution c S A (fun e => Empty e v b) z‖ ≤ ε := by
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
  by_cases e : z (.inr v) = z (.inl b)
  · rw [match_at z e];exact r z
  let f := fun s => rmul c z v ((layer s d).val v)
  have maps : Scales c S (fun d => Empty d v b) (turn z (.inr v)) z (coeff false (f false) (f true)) := by
    intro q hq pq
    have a : q.1.val v = d.1.val v := fixed_at (s := false) m h hq hd pq.1 p.1
    have b' : q.2.val v = d.2.val v := fixed_at (s := true) m h hq hd pq.2 p.2
    exact factor (s := false) (d := q) (at_R z a (off_axis h p.1)) (at_R z b' (off_axis h p.2))
  have t : turn z (.inr v) (.inr v) = turn z (.inr v) (.inl b) := by
    simp [turn]
    exact (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ e
  have n : ∀ s, f s ≠ 0 := fun _ => nz _ _ _ _
  rw [←maps.norm_eq (coeff_ne (n false) (n true) _),match_at _ t]
  exact r _

assert_kernel_only Top.bounded
assert_kernel_only empty_bound
end
end TetraStereo.Clar.XYZ
