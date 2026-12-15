import TetraStereo.Combinatorics.UniversalNoiseHexGap
import TetraStereo.Combinatorics.UniversalNoiseHexRatio

/-!
# Identification with unknown positive gain

A gain is common to the channels of one explanation. Two different
explanations can fit different gains. Each reading lies between the
scaled prediction and h times that prediction. On any finite nonempty
set of positive channels, eliminating the gains yields pairwise
cross-product tests. For the six-ring the least collision factor is
attained by the twist, even if the two bond angles vary independently.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
noncomputable section

variable {ι : Type} {h : ℝ}

def FitsScale (h : ℝ) (a z : ι → ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ i, s*a i ≤ z i ∧ z i ≤ h*(s*a i)

section
variable [Fintype ι] [Nonempty ι] {a b z : ι → ℝ}

/-- A report can be checked without guessing its gain. -/
theorem scale_fit_iff (hh : 1 ≤ h) (ha : ∀ i, 0 < a i) :
    FitsScale h a z ↔ (∀ i, 0 < z i) ∧ ∀ i j, z i * a j ≤ h * (z j * a i) := by
  have hp := zero_lt_one.trans_le hh
  constructor
  · rintro ⟨s,hs,m⟩
    refine ⟨fun i => (mul_pos hs (ha i)).trans_le (m i).1,fun i j => ?_⟩
    calc
      _ ≤ h*(s*a i)*a j := mul_le_mul_of_nonneg_right (m i).2 (ha j).le
      _ = h*(s*a j*a i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (m j).1 (ha i).le) hp.le
  rintro ⟨hz,spread⟩
  obtain ⟨k,_,least⟩ := Finset.univ.exists_min_image (fun i => z i/a i) Finset.univ_nonempty
  refine ⟨z k/a k,div_pos (hz k) (ha k),fun i => ⟨?_,?_⟩⟩
  · exact (le_div_iff₀ (ha i)).mp (least i (Finset.mem_univ i))
  rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (ha k)]
  exact spread i k

/-- Two positive profiles admit a common report exactly when all pairs
of channels pass the cross-product comparison. -/
theorem scale_cross_iff (hh : 1 ≤ h) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (∃ z, FitsScale h a z ∧ FitsScale h b z) ↔
      ∀ i j, a i * b j ≤ h^2 * (a j * b i) := by
  have hp := zero_lt_one.trans_le hh
  constructor
  · rintro ⟨z,⟨s,hs,u⟩,⟨t,ht,w⟩⟩ i j
    apply le_of_mul_le_mul_left _ (mul_pos hs ht)
    calc
      _ = s*a i * (t*b j) := by ring
      _ ≤ h*(t*b i) * (h*(s*a j)) :=
        mul_le_mul ((u i).1.trans (w i).2) ((w j).1.trans (u j).2)
          (mul_pos ht (hb j)).le (mul_pos hp (mul_pos ht (hb i))).le
      _ = _ := by ring
  intro cross
  obtain ⟨k,_,least⟩ := Finset.univ.exists_min_image (fun i => b i/a i) Finset.univ_nonempty
  let s := h*b k/a k
  have hs : 0 < s := div_pos (mul_pos hp (hb k)) (ha k)
  refine ⟨fun i => max (s*a i) (b i),⟨s,hs,fun i => ⟨le_max_left _ _,?_⟩⟩,
    ⟨1,zero_lt_one,fun i => ?_⟩⟩
  · apply max_le (le_mul_of_one_le_left (mul_pos hs (ha i)).le hh)
    unfold s
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (ha k)]
    linarith only [cross k i]
  rw [one_mul]
  refine ⟨le_max_right _ _, max_le ?_ (le_mul_of_one_le_left (hb i).le hh)⟩
  have li := (le_div_iff₀ (ha i)).mp (least i (Finset.mem_univ i))
  unfold s
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left li hp.le

end

variable {q q₀ : ℝ} {v : Reading} (lo : 1 < q) (hi : q < 3) (hh : 1 ≤ h)

theorem flexible_positive (lo : 1 < q) (hv : v ∈ flexible q) (i : Fin 3) : 0 < v i := by
  obtain ⟨m,u,g,rfl⟩ := (image_iff q v).mp hv.2
  exact g.positive lo i

theorem scale_spread_iff (hh : 1 ≤ h) (bot : 1 < q₀) (pos : ∀ i, 0 < v i) :
    (∃ z, FitsScale h (center q₀) z ∧ FitsScale h v z) ↔
      ∀ i j, v i ≤ h^2 * v j := by
  have p : 0 < q₀+1 := by linarith only [bot]
  rw [scale_cross_iff (a := center q₀) hh (fun _ => p) pos]
  unfold center
  constructor
  · intro g i j
    apply le_of_mul_le_mul_left _ p
    linarith only [g j i]
  intro g i j
  linarith only [mul_le_mul_of_nonneg_left (g j i) p.le]

include lo hi

theorem ratio_chord (hv : v ∈ flexible q) : ∃ i j, General.ratio q * v j ≤ v i := by
  obtain ⟨a,b,c,d,e⟩ := gap_rules lo hv
  have cap (i : Fin 3) : deficit q v i < q+1 := sub_lt_self _ (flexible_positive lo hv i)
  have g := General.ratio_gap lo hi a b c d e (cap 0) (cap 1) (cap 2)
  have eq : ![q+1-deficit q v 0,q+1-deficit q v 1,q+1-deficit q v 2] = v := by
    funext i
    fin_cases i <;> simp [deficit]
  simpa only [eq] using g

include hh

theorem scale_collision_independent_iff (bot : 1 < q₀) :
    (∃ v ∈ flexible q, ∃ z, FitsScale h (center q₀) z ∧ FitsScale h v z) ↔
      General.ratio q ≤ h^2 := by
  constructor
  · rintro ⟨v,hv,shared⟩
    obtain ⟨i,j,g⟩ := ratio_chord lo hi hv
    have e := (scale_spread_iff hh bot (flexible_positive lo hv)).mp shared
    exact le_of_mul_le_mul_right (g.trans (e i j)) (flexible_positive lo hv j)
  intro bound
  let v : Reading := ![q+1+General.k q/2,q+1-General.k q,q+1-General.k q]
  have mem : v ∈ flexible q := twist_mem lo hi
  refine ⟨v,mem,(scale_spread_iff hh bot (flexible_positive lo mem)).mpr ?_⟩
  have top (i : Fin 3) : v i ≤ q+1+General.k q/2 := by
    fin_cases i <;> simp [v] <;> linarith only [General.k_pos lo hi]
  have low (i : Fin 3) : q+1-General.k q ≤ v i := by
    fin_cases i <;> simp [v]
    linarith only [General.k_pos lo hi]
  intro i j
  calc
    v i ≤ q+1+General.k q/2 := top i
    _ = General.ratio q * (q+1-General.k q) := (General.ratio_twist lo hi).symm
    _ ≤ h^2 * v j := mul_le_mul bound (low j)
      (show 0 ≤ q+1-General.k q by linarith only [lo,General.k_lt lo hi]) (sq_nonneg h)

theorem scale_collision_iff :
    (∃ v ∈ flexible q, ∃ z, FitsScale h (center q) z ∧ FitsScale h v z) ↔
      General.ratio q ≤ h^2 :=
  scale_collision_independent_iff lo hi hh lo

/-- The angles of the two explanations are independently unknown.
The common upper endpoint q is allowed and strictly below 3. -/
theorem scale_collision_upto_iff :
    (∃ x ∈ Set.Ioc 1 q, ∃ y ∈ Set.Ioc 1 q, ∃ v ∈ flexible y,
      ∃ z, FitsScale h (center x) z ∧ FitsScale h v z) ↔ General.ratio q ≤ h^2 := by
  constructor
  · rintro ⟨x,hx,y,hy,shared⟩
    exact (General.ratio_anti hy.1 hy.2 hi).trans
      ((scale_collision_independent_iff hy.1 (hy.2.trans_lt hi) hh hx.1).mp shared)
  exact fun e => ⟨q,⟨lo,le_rfl⟩,q,⟨lo,le_rfl⟩,(scale_collision_iff lo hi hh).mpr e⟩

/-- A single classifier works over the entire interval precisely below
the collision threshold. It only needs to test the central profile. -/
theorem scale_sharp :
    (∃ d : Reading → Bool,
      (∀ x ∈ Set.Ioc 1 q, ∀ z, FitsScale h (center x) z → d z = true) ∧
      (∀ y ∈ Set.Ioc 1 q, ∀ v ∈ flexible y, ∀ z, FitsScale h v z → d z = false)) ↔
    h^2 < General.ratio q := by
  constructor
  · rintro ⟨d,yes,no⟩
    by_contra! le
    obtain ⟨x,hx,y,hy,v,hv,z,hxv,hyv⟩ := (scale_collision_upto_iff lo hi hh).mpr le
    exact Bool.noConfusion ((yes x hx z hxv).symm.trans (no y hy v hv z hyv))
  intro lt
  let test (z : Reading) := (∀ i, 0 < z i) ∧ ∀ i j, z i ≤ h*z j
  have spec (x : ℝ) (bot : 1 < x) (z : Reading) :
      FitsScale h (center x) z ↔ test z := by
    have p : 0 < x+1 := by linarith only [bot]
    rw [scale_fit_iff (a := center x) hh (fun _ => p)]
    simp only [test,center,← mul_assoc,mul_le_mul_iff_left₀ p]
  classical
  refine ⟨fun z => decide (test z),fun x hx z hz => decide_eq_true ((spec x hx.1 z).mp hz),?_⟩
  intro y hy v hv z hz
  apply decide_eq_false
  intro hit
  exact lt.not_ge ((scale_collision_upto_iff lo hi hh).mp
    ⟨q,⟨lo,le_rfl⟩,y,hy,v,hv,z,(spec q lo z).mpr hit,hz⟩)

assert_kernel_only scale_fit_iff
assert_kernel_only scale_cross_iff
assert_kernel_only flexible_positive
assert_kernel_only scale_spread_iff
assert_kernel_only ratio_chord
assert_kernel_only scale_collision_independent_iff
assert_kernel_only scale_collision_iff
assert_kernel_only scale_collision_upto_iff
assert_kernel_only scale_sharp
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
