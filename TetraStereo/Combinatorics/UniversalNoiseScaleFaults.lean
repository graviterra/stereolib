import TetraStereo.Combinatorics.UniversalNoiseHexScale

/-!
# Unknown gain and independent arbitrary channel faults

Each explanation chooses its own positive gain and fault set. On the
channels trusted by both explanations, the gain test is pairwise. The
union of the fault sets must therefore cover all ratio conflicts.
Conversely, split any such cover between the two explanations and fill
each discarded coordinate with the value required by the other one.
Even when no coordinate survives, this gives a common observation.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open Finset
noncomputable section

variable {ι : Type} {h : ℝ} {a b : ι → ℝ}

def FitsScaleFaults (t : ℕ) (h : ℝ) (a z : ι → ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∃ E : Finset ι, E.card ≤ t ∧
    ∀ i ∉ E, s*a i ≤ z i ∧ z i ≤ h*(s*a i)

variable [Fintype ι]

private theorem restricted (D : Finset ι) (hh : 1 ≤ h)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (cross : ∀ i ∉ D, ∀ j ∉ D, a i * b j ≤ h^2 * (a j * b i)) :
    ∃ (z : ι → ℝ) (s u : ℝ), 0 < s ∧ 0 < u ∧ ∀ i ∉ D,
      (s*a i ≤ z i ∧ z i ≤ h*(s*a i)) ∧ (u*b i ≤ z i ∧ z i ≤ h*(u*b i)) := by
  classical
  by_cases alive : Nonempty {i // i ∉ D}
  · obtain ⟨w,⟨s,hs,f⟩,⟨u,hu,g⟩⟩ := (scale_cross_iff hh
      (fun i : {i // i ∉ D} => ha i.val) (fun i => hb i.val)).mpr
      (fun i j => cross _ i.property _ j.property)
    refine ⟨fun i => if hi : i ∉ D then w ⟨i,hi⟩ else 0,s,u,hs,hu,fun i hi => ?_⟩
    simp only [dif_pos hi]
    exact ⟨f ⟨i,hi⟩,g ⟨i,hi⟩⟩
  exact ⟨a,1,1,zero_lt_one,zero_lt_one,fun i hi => (alive ⟨⟨i,hi⟩⟩).elim⟩

/-- The union budget is exact even for unequal numbers of faults. -/
theorem scale_faults_cross_add_iff (r t : ℕ) (hh : 1 ≤ h)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (∃ z, FitsScaleFaults r h a z ∧ FitsScaleFaults t h b z) ↔
      ∃ D : Finset ι, D.card ≤ r+t ∧
        ∀ i ∉ D, ∀ j ∉ D, a i * b j ≤ h^2 * (a j * b i) := by
  classical
  constructor
  · rintro ⟨z,⟨s,hs,E,e,f⟩,⟨u,hu,F,g,w⟩⟩
    refine ⟨E ∪ F,(card_union_le _ _).trans (Nat.add_le_add e g),?_⟩
    intro i hi j hj
    simp only [mem_union,not_or] at hi hj
    apply le_of_mul_le_mul_left _ (mul_pos hs hu)
    calc
      _ = s*a i * (u*b j) := by ring
      _ ≤ h*(u*b i) * (h*(s*a j)) :=
        mul_le_mul ((f i hi.1).1.trans (w i hi.2).2) ((w j hj.2).1.trans (f j hj.1).2)
          (mul_pos hu (hb j)).le (mul_pos (zero_lt_one.trans_le hh) (mul_pos hu (hb i))).le
      _ = _ := by ring
  rintro ⟨D,size,cross⟩
  obtain ⟨v,s,u,hs,hu,good⟩ := restricted D hh ha hb cross
  obtain ⟨E,sub,count⟩ := exists_subset_card_eq (min_le_right r D.card)
  have left : E.card ≤ r := count.trans_le (min_le_left _ _)
  have right : (D \ E).card ≤ t := by
    rw [card_sdiff_of_subset sub,count]
    omega
  let z := fun i => if i ∈ E then u*b i else if i ∈ D then s*a i else v i
  refine ⟨z,⟨s,hs,E,left,fun i hi => ?_⟩,⟨u,hu,D \ E,right,fun i hi => ?_⟩⟩
  · simp only [z,if_neg hi]
    split
    · exact ⟨le_rfl,le_mul_of_one_le_left (mul_pos hs (ha i)).le hh⟩
    exact (good i ‹i ∉ D›).1
  by_cases he : i ∈ E
  · simp only [z,if_pos he]
    exact ⟨le_rfl,le_mul_of_one_le_left (mul_pos hu (hb i)).le hh⟩
  have hd : i ∉ D := fun hd => hi (mem_sdiff.mpr ⟨hd,he⟩)
  simp only [z,if_neg he,if_neg hd]
  exact (good i hd).2

theorem scale_faults_cross_iff (t : ℕ) (hh : 1 ≤ h)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (∃ z, FitsScaleFaults t h a z ∧ FitsScaleFaults t h b z) ↔
      ∃ D : Finset ι, D.card ≤ 2*t ∧
        ∀ i ∉ D, ∀ j ∉ D, a i * b j ≤ h^2 * (a j * b i) := by
  rw [two_mul]
  exact scale_faults_cross_add_iff t t hh ha hb

/-- Ratio window anchored at a measured channel. -/
def ratioWindow (h : ℝ) (a b : ι → ℝ) (k : ι) : Finset ι :=
  univ.filter fun i => b k/a k ≤ b i/a i ∧ b i/a i ≤ h^2*(b k/a k)

omit [Fintype ι] in
private theorem ratio_test (ha : ∀ i, 0 < a i) (i j : ι) :
    a i * b j ≤ h^2 * (a j * b i) ↔ b j/a j ≤ h^2*(b i/a i) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (ha j) (ha i)]
  constructor <;> intro e <;> linarith only [e]

/-- Sorting the ratios reduces the cover test to finding a closed window
containing enough channels. The first branch includes the empty index type. -/
theorem scale_faults_window_iff (t : ℕ) (hh : 1 ≤ h)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (∃ z, FitsScaleFaults t h a z ∧ FitsScaleFaults t h b z) ↔
      Fintype.card ι ≤ 2*t ∨
        ∃ k, Fintype.card ι - 2*t ≤ (ratioWindow h a b k).card := by
  classical
  rw [scale_faults_cross_iff t hh ha hb]
  constructor
  · rintro ⟨D,size,cross⟩
    by_cases full : Fintype.card ι ≤ 2*t
    · exact .inl full
    have ne : (Dᶜ).Nonempty := by
      rw [← card_pos,card_compl]
      omega
    obtain ⟨k,hk,least⟩ := Dᶜ.exists_min_image (fun i => b i/a i) ne
    have sub : Dᶜ ⊆ ratioWindow h a b k := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,least i hi,
        (ratio_test ha k i).mp (cross k (mem_compl.mp hk) i (mem_compl.mp hi))⟩
    refine .inr ⟨k,le_trans ?_ (card_le_card sub)⟩
    rw [card_compl]
    omega
  rintro (full|⟨k,win⟩)
  · exact ⟨univ,by rwa [card_univ],fun i hi => (hi (mem_univ i)).elim⟩
  refine ⟨(ratioWindow h a b k)ᶜ,by rw [card_compl]; omega,?_⟩
  intro i hi j hj
  simp only [mem_compl,not_not,ratioWindow,mem_filter,mem_univ,true_and] at hi hj
  exact (ratio_test ha i j).mpr (hj.2.trans (mul_le_mul_of_nonneg_left hi.1 (sq_nonneg h)))

/-- Exact binary classification for two arbitrary sets of positive profiles.
The decoder may accept when any profile from A explains the observation. -/
theorem scale_faults_decode_iff (t : ℕ) (hh : 1 ≤ h) (A B : Set (ι → ℝ))
    (ha : ∀ a ∈ A, ∀ i, 0 < a i) (hb : ∀ b ∈ B, ∀ i, 0 < b i) :
    (∃ d : (ι → ℝ) → Bool,
      (∀ a ∈ A, ∀ z, FitsScaleFaults t h a z → d z = true) ∧
      (∀ b ∈ B, ∀ z, FitsScaleFaults t h b z → d z = false)) ↔
    ∀ a ∈ A, ∀ b ∈ B, 2*t < Fintype.card ι ∧
      ∀ k, (ratioWindow h a b k).card < Fintype.card ι - 2*t := by
  classical
  constructor
  · rintro ⟨d,yes,no⟩ a ha' b hb'
    have disjoint : ¬ ∃ z, FitsScaleFaults t h a z ∧ FitsScaleFaults t h b z := by
      rintro ⟨z,za,zb⟩
      exact Bool.noConfusion ((yes a ha' z za).symm.trans (no b hb' z zb))
    rw [scale_faults_window_iff t hh (ha a ha') (hb b hb')] at disjoint
    simpa only [not_or,not_le,not_exists] using disjoint
  intro sep
  refine ⟨fun z => decide (∃ a ∈ A, FitsScaleFaults t h a z),?_,?_⟩
  · exact fun a ha' z za => decide_eq_true ⟨a,ha',za⟩
  intro b hb' z zb
  apply decide_eq_false
  rintro ⟨a,ha',za⟩
  have e := (scale_faults_window_iff t hh (ha a ha') (hb b hb')).mp ⟨z,za,zb⟩
  obtain ⟨big,narrow⟩ := sep a ha' b hb'
  exact e.elim big.not_ge (fun ⟨k,wide⟩ => (narrow k).not_ge wide)

/-- One surviving shared channel cannot distinguish any two positive
profiles when the gains are independent. -/
theorem scale_faults_few (r t : ℕ) (hh : 1 ≤ h)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (few : Fintype.card ι ≤ r+t+1) :
    ∃ z, FitsScaleFaults r h a z ∧ FitsScaleFaults t h b z := by
  classical
  rw [scale_faults_cross_add_iff r t hh ha hb]
  by_cases full : Fintype.card ι ≤ r+t
  · exact ⟨univ,by rwa [card_univ],fun i hi => (hi (mem_univ i)).elim⟩
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  refine ⟨univ.erase k,?_,?_⟩
  · rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  intro i hi j hj
  simp only [mem_erase,mem_univ,and_true,not_not] at hi hj
  rw [hi,hj]
  exact le_mul_of_one_le_left (mul_pos (ha k) (hb k)).le (one_le_pow₀ hh)

/-- A twist has two identical readings. Against it a central profile can
fail with only one faulty channel in total, even at h = 1. -/
theorem scale_faults_twist {q q₀ : ℝ} (lo : 1 < q) (hi : q < 3) (bot : 1 < q₀)
    (hh : 1 ≤ h) :
    ∃ v ∈ flexible q, ∃ z, FitsScaleFaults 1 h (center q₀) z ∧ FitsScaleFaults 0 h v z := by
  let v : Reading := ![q+1+General.k q/2,q+1-General.k q,q+1-General.k q]
  have mem : v ∈ flexible q := twist_mem lo hi
  have pos : ∀ i, 0 < center q₀ i := fun _ => by unfold center; linarith only [bot]
  have pv := flexible_positive lo mem
  refine ⟨v,mem,(scale_faults_cross_add_iff 1 0 hh pos pv).mpr ⟨{0},by decide,?_⟩⟩
  intro i hi' j hj'
  have same (l : Fin 3) (hl : l ∉ ({0} : Finset (Fin 3))) : v l = v 1 := by
    fin_cases l
    · exact (hl (by decide)).elim
    · rfl
    rfl
  rw [same i hi',same j hj']
  exact le_mul_of_one_le_left (mul_pos (pos i) (pv 1)).le (one_le_pow₀ hh)

assert_kernel_only scale_faults_twist
assert_kernel_only scale_faults_decode_iff
assert_kernel_only scale_faults_few
assert_kernel_only scale_faults_cross_add_iff
assert_kernel_only scale_faults_cross_iff
assert_kernel_only scale_faults_window_iff
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
