import TetraStereo.Combinatorics.UniversalMolIdealThreeDihedral

/-!
# Mirror separation is observable on four consecutive carbons
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonStrip
open scoped InnerProductSpace
variable {s d : ℝ} {i j k : ℕ} {a b c x y z : V}

theorem observed_ne (hd : 0 < d) (hs : d < s) (hk : 2 ≤ k)
    {l : ℝ} (h : Observed s d k l) : l ≠ 0 := by
  obtain ⟨a,b,x,t,rfl⟩ := (image hd (hd.trans hs) _).mp h
  exact mul_ne_zero (mul_pos (hd.trans hs) hd).ne' (locked hd hs hk t)

theorem opposite (hd : 0 < d) (hs : d < s) {l : ℝ} (h : Observed s d k l) :
    Observed s d k (-l) := by
  obtain ⟨a,b,x,t,rfl⟩ := (image hd (hd.trans hs) _).mp h
  exact (image hd (hd.trans hs) _).mpr ⟨-a,-b,-x,mirror t,by rw [mirrored,mul_neg]⟩

theorem separated_iff (hd : 0 < d) (hs : d < s) (hk : 2 ≤ k) :
    Closes s d (word 1 k k) ↔
    ∃ l, 0 < l ∧ Observed s d k l ∧ Observed s d k (-l) := by
  constructor
  · intro h
    obtain ⟨a,b,x,_,m,_,r⟩ := both hd hs hk h
    have w := (image (k:=k) hd (hd.trans hs) _).mpr ⟨_,_,_,m,rfl⟩
    exact ⟨_,mul_pos (mul_pos (hd.trans hs) hd) r,w,opposite hd hs w⟩
  rintro ⟨_,_,⟨o,p,q,r,u,v,f,_⟩,_⟩
  exact (closes_chain s d (hd.trans hs) hd _).mpr
    ((front_iff s d k).mp ⟨o,p,q,r,u,v,f⟩)

theorem frozen (hd : 0 < d) (hs : d < s) (hk : 2 ≤ k)
    {o p q r u v : V} (h : Front s d k o p q r u v) : vol p q r u ≠ 0 :=
  observed_ne hd hs hk ⟨o,p,q,r,u,v,h,rfl⟩

/-- No continuity of the other atoms is needed. The four local positions
cannot connect opposite signs even if every frame can choose its own two
lengths and an unrelated completion of the rest of the backbone. -/
theorem four_atom_barrier (hk : 2 ≤ k) (p q r u : ℝ → V)
    (hp : ContinuousOn p (Set.Icc 0 1)) (hq : ContinuousOn q (Set.Icc 0 1))
    (hr : ContinuousOn r (Set.Icc 0 1)) (hu : ContinuousOn u (Set.Icc 0 1))
    (ok : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ s d o v, 0 < d ∧ d < s ∧
      Front s d k o (p t) (q t) (r t) (u t) v)
    (lo : vol (p 0) (q 0) (r 0) (u 0) < 0)
    (hi : 0 < vol (p 1) (q 1) (r 1) (u 1)) : False := by
  have g : ContinuousOn (fun t => vol (p t) (q t) (r t) (u t)) (Set.Icc 0 1) := by
    unfold vol det
    fun_prop
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) g
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨lo.le,hi.le⟩)
  obtain ⟨s,d,o,v,hd,hs,f⟩ := ok t ht
  exact frozen hd hs hk f e

/-- Reversing the directed record interchanges the two equal-length arms.
The new turn uses −c instead of b. The ordering change and the sign
change cancel, even though spatial inversion alone reverses the sign. -/
theorem reverse_mark (h : Marked s d k a b x) :
    Marked s d k (-a) (a+b) (-x) ∧ det (-a) (a+b) (-x) = det a b x := by
  obtain ⟨c,y,z,ab,bc,ca,hx,hy,hz,w⟩ := h
  have r : a+b = -c := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_assoc,triangle ab bc ca]
  constructor
  · rw [r]
    exact mirror ⟨b,z,y,ca.symm,bc.symm,ab.symm,hx,hz,hy,by convert w using 1; abel⟩
  simp [det]
  ring

assert_kernel_only observed_ne
assert_kernel_only opposite
assert_kernel_only separated_iff
assert_kernel_only frozen
assert_kernel_only four_atom_barrier
assert_kernel_only reverse_mark
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
