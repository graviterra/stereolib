import TetraStereo.Engine.RingContactLaw
import TetraStereo.Engine.RingContactReplay

/-!
# Changing one contact exchanges identifiable mixtures in strychnine

The first signal is H11(pro-R) to H23(pro-R). The original second signal
is the H11 geminal pair. The replacement is H22 to H23(pro-R). All are
inverse-sixth moments of the same five screened coordinate records.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingContactExample
open RingContactAffine RingContactRange RingContactLaw
noncomputable section

variable {X : Type*} {F : X → ℝ} {a c d e : X}

/-- If a state has both larger and smaller first-signal neighbours, at most
one partner on the lower side can give a strictly supporting segment. -/
theorem one_lower (ac : a ≠ c) (ad : F a < F d) (cd : F c < F d)
    (de : F d < F e) (H : X → ℝ) :
    ¬ (OneSide F H a d ∧ OneSide F H c d) := by
  have da : a ≠ d := ne_of_apply_ne F ad.ne
  have dc : c ≠ d := ne_of_apply_ne F cd.ne
  have ea : e ≠ a := ne_of_apply_ne F (ad.trans de).ne'
  have ec : e ≠ c := ne_of_apply_ne F (cd.trans de).ne'
  have ed : e ≠ d := ne_of_apply_ne F de.ne'
  have skew : det F H a d c = -det F H c d a := by unfold det; ring
  have identity :
      (F d-F c)*det F H a d e - (F d-F a)*det F H c d e +
      (F e-F d)*det F H a d c = 0 := by unfold det; ring
  rintro ⟨p|p,q|q⟩
  · linarith only [skew,p c ac.symm dc,q a ac da]
  · linarith only [identity,mul_pos (sub_pos.mpr cd) (p e ea ed),
      mul_neg_of_pos_of_neg (sub_pos.mpr ad) (q e ec ed),
      mul_pos (sub_pos.mpr de) (p c ac.symm dc)]
  · linarith only [identity,mul_neg_of_pos_of_neg (sub_pos.mpr cd) (p e ea ed),
      mul_pos (sub_pos.mpr ad) (q e ec ed),
      mul_neg_of_pos_of_neg (sub_pos.mpr de) (p c ac.symm dc)]
  · linarith only [skew,p c ac.symm dc,q a ac da]

open RingContactReplay.Alkaloid
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def R (x : Row) : ℝ := ↑(RingStrychnine.reference (geom x))

theorem old_side : OneSide L S .a .d := by
  right
  intro x ha hd
  unfold det L S
  norm_cast
  cases x
  · exact (ha rfl).elim
  · decide +kernel
  · decide +kernel
  · exact (hd rfl).elim
  · decide +kernel

theorem new_side : OneSide L R .c .d := by
  left
  intro x hc hd
  unfold det L R
  norm_cast
  cases x
  · decide +kernel
  · decide +kernel
  · exact (hc rfl).elim
  · exact (hd rfl).elim
  · decide +kernel

/-- The major and K2 rows are internal to both scalar orders. -/
theorem straddle :
    (L .a < L .c ∧ L .c < L .d ∧ L .d < L .e) ∧
    (R .e < R .d ∧ R .d < R .c ∧ R .c < R .b) := by
  unfold L R
  norm_cast
  decide +kernel

/-- No scalar replacement for the second channel can preserve both edges. -/
theorem no_both (H : Row → ℝ) : ¬ (OneSide L H .a .d ∧ OneSide L H .c .d) := by
  obtain ⟨⟨ac,cd,de⟩,_⟩ := straddle
  exact one_lower (ne_of_apply_ne L ac.ne) (ac.trans cd) cd de H

theorem old_miss : ¬ OneSide L S .c .d := fun h => no_both S ⟨old_side,h⟩

theorem new_miss : ¬ OneSide L R .a .d := fun h => no_both R ⟨h,new_side⟩

/-- A single occupied state strictly between two other signal values suffices
for ambiguity. Replacing its mass by the two other states leaves that mean. -/
theorem internal_ambiguous {μ : Law X} (hc : Positive μ c) (lo : F a < F c) (hi : F c < F e) :
    ¬ Single F μ := by
  classical
  obtain ⟨t,ht,eq⟩ := interpolate lo.le hi.le
  let ν := pairLaw a e t ht.1 ht.2
  have matchF : ν.mean F = (1-0)*F c+0*F c := by
    simpa [ν,mean_pair,seg] using eq
  intro h
  have bad := replace_pair h hc hc ν 0 matchF matchF (fun x => if x = c then 1 else 0)
  simp [ν,mean_pair,ne_of_apply_ne F lo.ne,ne_of_apply_ne F hi.ne'] at bad

/-- Each of the two new channels alone loses every distribution with positive
weight on the major row or K2. This includes both pure endpoints. -/
theorem individually {μ : Law Row} (p : Positive μ .c ∨ Positive μ .d) :
    ¬ Single L μ ∧ ¬ Single R μ := by
  obtain ⟨⟨ac,cd,de⟩,⟨ed,dc,cb⟩⟩ := straddle
  rcases p with hc|hd
  · exact ⟨internal_ambiguous hc ac (cd.trans de),internal_ambiguous hc (ed.trans dc) cb⟩
  · exact ⟨internal_ambiguous hd (ac.trans cd) de,internal_ambiguous hd ed (dc.trans cb)⟩

/-- The old two moments of the Schmidt major row are exactly reproducible by
a distribution on the three Koos rows. The coefficients are oriented areas. -/
def wA := det L S .b .d .c / det L S .a .b .d
def wB := det L S .d .a .c / det L S .a .b .d
def wD := det L S .a .b .c / det L S .a .b .d

theorem mimic_weights :
    (0 < wA ∧ 0 < wB ∧ 0 < wD ∧ wA + wB + wD = 1) ∧
    wA*L .a + wB*L .b + wD*L .d = L .c ∧
    wA*S .a + wB*S .b + wD*S .d = S .c := by
  unfold wA wB wD det L S
  norm_cast
  decide +kernel

def mimic : Law Row where
  size := 3
  site := fun i => if i = 0 then .a else if i = 1 then .b else .d
  weight := fun i => if i = 0 then wA else if i = 1 then wB else wD
  nonneg := by
    intro i
    obtain ⟨a,b,d,_⟩ := mimic_weights.1
    split
    · exact a.le
    split
    · exact b.le
    · exact d.le
  total := by simpa [Fin.sum_univ_three] using mimic_weights.1.2.2.2

theorem old_hides_major {μ : Law Row} (p : Positive μ .c) : ¬ Determines L S μ := by
  intro h
  have f : mimic.mean L = (1-0)*L .c+0*L .c := by
    simpa [mimic,Law.mean,Fin.sum_univ_three] using mimic_weights.2.1
  have g : mimic.mean S = (1-0)*S .c+0*S .c := by
    simpa [mimic,Law.mean,Fin.sum_univ_three] using mimic_weights.2.2
  have bad := replace_pair h p p mimic 0 f g
    (fun x => match x with | .c => 1 | _ => 0)
  simp [mimic,Law.mean,Fin.sum_univ_three] at bad

def offMajor : Row → ℝ
  | .c => 0
  | _ => 1

/-- In the calibrated units of these two moments, replacing any unit of
major-row weight by other structures raises their sum by at least 982. -/
theorem major_stability (μ : Law Row) :
    982 * μ.mean offMajor ≤ μ.mean L + μ.mean R - (L .c + R .c) := by
  have bound (x : Row) : 982 * offMajor x ≤ L x + R x - (L .c + R .c) := by
    cases x <;> simp only [offMajor,L,R,mul_one,mul_zero] <;> norm_cast <;> decide +kernel
  have e (i) : 982 * (μ.weight i * offMajor (μ.site i)) ≤
      μ.weight i * L (μ.site i) + μ.weight i * R (μ.site i) - μ.weight i * (L .c + R .c) := by
    linarith only [mul_le_mul_of_nonneg_left (bound (μ.site i)) (μ.nonneg i)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)
  simpa only [Law.mean,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,μ.total,one_mul] using h

/-- On the same sample the original pair is ambiguous, while replacing
the geminal contact by H22 to H23(pro-R) forces all five row weights. -/
theorem swap_major :
    ¬ Determines L S (pureLaw .c) ∧ Synergy L R (pureLaw .c) := by
  have p : Positive (pureLaw .c) Row.c := ⟨(0 : Fin 1),zero_lt_one,rfl⟩
  obtain ⟨l,r⟩ := individually (Or.inl p)
  refine ⟨old_hides_major p,l,r,?_⟩
  intro ν f h g
  rw [mean_pure] at f h ⊢
  have sum := major_stability ν
  rw [f,h] at sum
  have pos (x : Row) : 0 ≤ offMajor x := by cases x <;> simp [offMajor]
  have only (i) (hi : 0 < ν.weight i) : ν.site i = .c := by
    have le : ν.weight i * offMajor (ν.site i) ≤ ν.mean offMajor :=
      Finset.single_le_sum (f := fun j => ν.weight j * offMajor (ν.site j))
        (fun j _ => mul_nonneg (ν.nonneg j) (pos _)) (Finset.mem_univ i)
    by_contra no
    have eq : offMajor (ν.site i) = 1 := by
      cases hx : ν.site i
      · rfl
      · rfl
      · exact (no hx).elim
      · rfl
      · rfl
    rw [eq] at le
    linarith only [le,sum,hi]
  calc
    ν.mean g = ∑ i, ν.weight i * g .c := by
      apply Finset.sum_congr rfl
      intro i _
      rcases (ν.nonneg i).eq_or_lt with z|u
      · simp [← z]
      · rw [only i u]
    _ = _ := by rw [← Finset.sum_mul,ν.total,one_mul]

assert_kernel_only one_lower
assert_kernel_only old_side
assert_kernel_only new_side
assert_kernel_only straddle
assert_kernel_only no_both
assert_kernel_only old_miss
assert_kernel_only new_miss
assert_kernel_only internal_ambiguous
assert_kernel_only individually
assert_kernel_only mimic_weights
assert_kernel_only old_hides_major
assert_kernel_only major_stability
assert_kernel_only swap_major

end
end TetraStereo.Engine.RingContactExample
