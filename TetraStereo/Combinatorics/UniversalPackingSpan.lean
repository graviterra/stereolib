import TetraStereo.Combinatorics.UniversalPackingFieldBase

/-!
# A shared rational spanning set for every coordinate of a drawing

A quadratic step may be redundant. The argument covers a vanishing
discriminant or a square root already in the preceding field.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {K : Subfield ℝ} {x : ℝ}

private def PairForm (K : Subfield ℝ) (x z : ℝ) :=
  ∃ a ∈ K, ∃ b ∈ K, z = a + b*x

private theorem pair_of_mem {a : ℝ} (ha : a ∈ K) : PairForm K x a :=
  ⟨a,ha,0,K.zero_mem,by ring⟩

private theorem pair_inv (hx : x^2 ∈ K) (a b : ℝ) (ha : a ∈ K) (hb : b ∈ K) :
    PairForm K x (a+b*x)⁻¹ := by
  by_cases h : a-b*x = 0
  · rw [← sub_eq_zero.mp h]
    exact pair_of_mem (K.inv_mem (K.add_mem ha ha))
  by_cases z : a+b*x = 0
  · rw [z,inv_zero]
    exact pair_of_mem K.zero_mem
  let D := a^2-b^2*x^2
  have hd : D ∈ K := K.sub_mem (K.pow_mem ha 2) (K.mul_mem (K.pow_mem hb 2) hx)
  have e : D = (a+b*x)*(a-b*x) := by unfold D; ring
  refine ⟨a/D,K.div_mem ha hd,-b/D,K.div_mem (K.neg_mem hb) hd,?_⟩
  rw [e]
  field_simp
  ring

private theorem pair_step (hx : x^2 ∈ K) {y : ℝ}
    (hy : y ∈ Subfield.closure (insert x (K : Set ℝ))) : PairForm K x y := by
  refine Subfield.closure_induction (p:=fun z _ => PairForm K x z)
    ?_ (pair_of_mem K.one_mem) ?_ ?_ ?_ ?_ hy
  · rintro a (rfl|ha)
    · exact ⟨0,K.zero_mem,1,K.one_mem,by ring⟩
    exact pair_of_mem ha
  · rintro _ _ _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a+c,K.add_mem ha hc,b+d,K.add_mem hb hd,by ring⟩
  · rintro _ _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨-a,K.neg_mem ha,-b,K.neg_mem hb,by ring⟩
  · rintro _ _ ⟨a,ha,b,hb,rfl⟩
    exact pair_inv hx a b ha hb
  rintro _ _ _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
  exact ⟨_,K.add_mem (K.mul_mem ha hc) (K.mul_mem (K.mul_mem hb hd) hx),
    _,K.add_mem (K.mul_mem ha hd) (K.mul_mem hb hc),by ring⟩

private theorem span_scale {s : Finset ℝ} {U : Submodule ℚ ℝ}
    (h : ∀ z ∈ s, z*x ∈ U) {a : ℝ} (ha : a ∈ Submodule.span ℚ (s : Set ℝ)) :
    a*x ∈ U := by
  refine Submodule.span_induction (p:=fun z _ => z*x ∈ U) h (by simp) ?_ ?_ ha
  · intro b c _ _ hb hc
    rw [add_mul]
    exact U.add_mem hb hc
  intro q b _ hb
  rw [smul_mul_assoc]
  exact U.smul_mem q hb

theorem QuadraticTower.span {n : ℕ} (h : QuadraticTower n K) :
    ∃ s : Finset ℝ, s.card ≤ 2^n ∧ ∀ a ∈ K, a ∈ Submodule.span ℚ (s : Set ℝ) := by
  classical
  induction h with
  | base =>
    refine ⟨{1},by simp,?_⟩
    intro a ha
    have b : a ∈ (Rat.castHom ℝ).fieldRange := bot_le (a:=(Rat.castHom ℝ).fieldRange) ha
    obtain ⟨q,rfl⟩ := RingHom.mem_fieldRange.mp b
    have one : (1:ℝ) ∈ Submodule.span ℚ (↑({1} : Finset ℝ) : Set ℝ) :=
      Submodule.subset_span (by simp)
    simpa [Rat.smul_def] using Submodule.smul_mem _ q one
  | @step n L z _ hz ih =>
    obtain ⟨s,len,m⟩ := ih
    let t := s ∪ s.image (fun a => a*z)
    refine ⟨t,?_,?_⟩
    · have f := Finset.card_union_le s (s.image (fun a => a*z))
      have g : (s.image (fun a => a*z)).card ≤ s.card := Finset.card_image_le
      rw [pow_succ]
      unfold t
      omega
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := pair_step hz hy
    apply Submodule.add_mem
    · exact (Submodule.span_mono (show (s:Set ℝ) ⊆ (t:Set ℝ) from
        fun v hv => Finset.mem_union_left _ hv)) (m a ha)
    exact span_scale (fun v hv => Submodule.subset_span
      (show v*z ∈ t from Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩))) (m b hb)

assert_kernel_only QuadraticTower.span
end
end TetraStereo.Combinatorics.Universal.Packing
