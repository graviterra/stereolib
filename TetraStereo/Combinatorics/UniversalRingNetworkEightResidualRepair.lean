import TetraStereo.Combinatorics.UniversalRingNetworkEightResidual

/-!
# Exact distance to closure with the braced frame held fixed

In a common registered frame each extra site lies on a circle.
Returning either one to its central position closes the remaining
bond. All fully locked placements with that frame must return at least
one site in this way. The smaller measured factor is therefore twice
the squared distance to the nearest exact completion.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Flex UniversalStereo.Path Site

noncomputable def cost (q : Site → V) :=
  min (table q (u,a) + table q (u,b) - 2) (table q (v,c) + table q (v,d) - 8)

/-- A frame-preserving correction. Both moving sites may change. -/
def Correction (q z : Site → V) : Prop :=
  Locked Bond base z ∧ Function.Injective z ∧ ∀ k, k ≠ u → k ≠ v → z k = q k

variable {q : Site → V} {T : Motion}

private theorem spoke_lengths (h : Locked released base q)
    (fix : ∀ k, k ≠ u → k ≠ v → T (q k) = base k) :
    ‖T (q u)-base c‖^2 = 13 ∧ ‖T (q u)-base d‖^2 = 13 ∧
    ‖T (q v)-base a‖^2 = 10 ∧ ‖T (q v)-base b‖^2 = 10 := by
  have edge' (i j : Site) (e : released i j) (ju : j ≠ u) (jv : j ≠ v) :
      ‖T (q i)-base j‖^2 = sq i j := by
    rw [← fix _ ju jv,← dist_eq_norm,T.dist_eq,dist_eq_norm]
    exact (h i j e).trans (base_sq i j)
  exact ⟨(edge' u c (by decide) (by decide) (by decide)).trans (by norm_num [sq]),
    (edge' u d (by decide) (by decide) (by decide)).trans (by norm_num [sq]),
    (edge' v a (by decide) (by decide) (by decide)).trans (by norm_num [sq]),
    (edge' v b (by decide) (by decide) (by decide)).trans (by norm_num [sq])⟩

private theorem radii (h : Locked released base q)
    (fix : ∀ k, k ≠ u → k ≠ v → T (q k) = base k) :
    ‖T (q u)-base v‖^2 = 9 ∧ ‖T (q v)-base u‖^2 = 9 := by
  obtain ⟨uc,ud,va,vb⟩ := spoke_lengths h fix
  norm_num [base,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ] at uc ud va vb ⊢
  exact ⟨by linarith only [uc,ud],by linarith only [va,vb]⟩

private theorem snap (h : Locked released base q) (inj : Function.Injective q)
    (fix : ∀ k, k ≠ u → k ≠ v → T (q k) = base k)
    {i j : Site} (pair : (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (ray : ‖T (q j)-base i‖^2 = 9) :
    ∃ z, Correction q z ∧ (∀ k, k ≠ i → z k = q k) ∧ dist q z = ‖T (q i)-base i‖ := by
  let x := T.symm (base i)
  let z := Function.update q i x
  have changed : T (z i) = base i := by simp [z,x]
  have stays (k : Site) (e : k ≠ i) : z k = q k := Function.update_of_ne e _ _
  have onFrame (k : Site) (ki : k ≠ i) (kj : k ≠ j) : T (q k) = base k := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fix k ki kj
    exact fix k kj ki
  have atOther : table z (j,i) = 9 := by
    have ji : j ≠ i := by rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    change ‖z j-z i‖^2 = 9
    rw [← dist_eq_norm,← T.dist_eq,changed,stays j ji,dist_eq_norm]
    exact ray
  have restored (k : Site) (ki : k ≠ i) : table z (k,i) = table base (k,i) := by
    by_cases kj : k = j
    · subst k
      rw [atOther,base_sq]
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [sq]
    change ‖z k - z i‖^2 = ‖base k-base i‖^2
    rw [← dist_eq_norm,← T.dist_eq,changed,stays k ki,onFrame _ ki kj,dist_eq_norm]
  have avoids (k : Site) (ki : k ≠ i) : z k ≠ z i := by
    intro eq
    have bad : ‖base k-base i‖^2 = 0 := (restored _ ki).symm.trans (by simp [table,eq])
    exact (base_injective.ne ki) (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp bad)))
  have single : Function.Injective z := by
    intro k l eq
    by_cases ki : k = i
    · subst k
      exact (Classical.byContradiction fun li => avoids _ li eq.symm).symm
    by_cases li : l = i
    · subst l; exact (avoids _ ki eq).elim
    rw [stays k ki,stays l li] at eq
    exact inj eq
  have full : Locked Bond base z := by
    intro k l e
    by_cases kl : k = l
    · simp [table,kl]
    by_cases li : l = i
    · subst l; exact restored _ kl
    by_cases ki : k = i
    · subst k
      simpa only [table,norm_sub_rev (z l) (z i),norm_sub_rev (base l) (base i)]
        using restored _ li
    have free : released k l := by
      refine ⟨e,?_,?_⟩ <;> rintro ⟨rfl,rfl⟩ <;>
        rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
    simpa only [table,stays k ki,stays l li] using h _ _ free
  have d : dist (q i) (z i) = ‖T (q i)-base i‖ := by
    rw [← T.dist_eq,changed,dist_eq_norm]
  refine ⟨z,⟨full,single,?_⟩,stays,le_antisymm ?_ (d ▸ dist_le_pi_dist q z i)⟩
  · intro k ku kv
    apply stays
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  apply (dist_pi_le_iff (norm_nonneg _)).mpr
  intro k
  by_cases e : k = i
  · subst k; exact d.le
  simp [stays k e]

/-- The displacement of every frame-preserving exact placement is
bounded below by a quantity read from the released table. -/
theorem correction_lower_bound (h : Locked released base q) (inj : Function.Injective q)
    {z : Site → V} (corr : Correction q z) : cost q ≤ 2 * dist q z ^ 2 := by
  obtain ⟨T,fix,fu,fv,_⟩ := measurement_registration h inj
  have f (k : Site) (ku : k ≠ u) (kv : k ≠ v) : T (z k) = base k := by
    rw [corr.2.2 _ ku kv,fix _ ku kv]
  obtain ⟨uc,ud,va,vb⟩ := spoke_lengths (fun i j e => corr.1 i j e.1) f
  have uv : ‖T (z u)-T (z v)‖^2 = (3 : ℝ)^2 := by
    rw [← dist_eq_norm,T.dist_eq,dist_eq_norm]
    exact (corr.1 u v rfl).trans ((base_sq u v).trans (by norm_num [sq]))
  have forced := Fork.axis_lock (A := 1) (B := 2) (L := 3) (U := T (z u)) (W := T (z v))
    (by norm_num) (by norm_num)
    (uc.trans (by norm_num)) (ud.trans (by norm_num))
    (va.trans (by norm_num)) (vb.trans (by norm_num)) uv
  have lb (i : Site) (e : T (z i) = base i) : 2 * ‖T (q i)-base i‖^2 ≤ 2 * dist q z^2 := by
    rw [← e,← dist_eq_norm,T.dist_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist q z i) 2)
      (by norm_num)
  rw [cost,fu,fv]
  rcases forced with e|e
  · exact (min_le_left _ _).trans (lb u e)
  exact (min_le_right _ _).trans (lb v e)

/-- Move at most one site. This realizes the global minimum over all
injective exact corrections preserving the frame. -/
theorem correction (h : Locked released base q) (inj : Function.Injective q) :
    ∃ z, Correction q z ∧ (z u = q u ∨ z v = q v) ∧
      2 * dist q z ^ 2 = cost q ∧ dist q z ^ 4 ≤ 18 * (table q (u,v) - 9) := by
  obtain ⟨T,fix,fu,fv,_⟩ := measurement_registration h inj
  obtain ⟨ru,rv⟩ := radii h fix
  have bound (z : Site → V) (e : 2 * dist q z ^ 2 = cost q) :
      dist q z ^ 4 ≤ 18 * (table q (u,v) - 9) := by
    have b : cost q ^ 2 ≤ 72 * (table q (u,v) - 9) := measurement_bound h inj
    rw [← e] at b
    linarith only [b]
  rcases le_total (2 * ‖T (q u)-base u‖^2) (2 * ‖T (q v)-base v‖^2) with le|le
  · obtain ⟨z,corr,stays,d⟩ := snap h inj fix (.inl ⟨rfl,rfl⟩) rv
    have eq : 2 * dist q z ^ 2 = cost q := by rw [cost,fu,fv,min_eq_left le,d]
    exact ⟨z,corr,.inr (stays v (by decide)),eq,bound z eq⟩
  obtain ⟨z,corr,stays,d⟩ := snap h inj fix (.inr ⟨rfl,rfl⟩) ru
  have eq : 2 * dist q z ^ 2 = cost q := by rw [cost,fu,fv,min_eq_right le,d]
  exact ⟨z,corr,.inl (stays u (by decide)),eq,bound z eq⟩

assert_kernel_only correction_lower_bound
assert_kernel_only correction

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
