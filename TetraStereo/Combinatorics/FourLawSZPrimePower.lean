import TetraStereo.Combinatorics.FourLawSZEffective
import TetraStereo.Combinatorics.FourLawSZPeriodScalar
import TetraStereo.Combinatorics.FourLawSZShiftPeriod

/-! One failed period suffices under odd symmetry and an odd prime-power
quotient. Neither individual complex coefficients nor candidate rivals
occur in the test on the input. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Midpoint Reduction Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool} {u t : ZMod p}
  {X : Finset (ZMod p)} {q a b i e : ℕ}

theorem modes_congr {j : ℕ} (h : i ≡ j [MOD p-1]) :
    mode p i = mode p j := by
  rw [← card_step (p:=p)] at h
  ext d
  rw [mode,mode,AddChar.nsmul_apply,AddChar.nsmul_apply,
    ← AddChar.map_nsmul_eq_pow,← AddChar.map_nsmul_eq_pow]
  exact congrArg _ (nsmul_eq_nsmul_iff_modEq.mpr (h.of_dvd addOrderOf_dvd_card))

theorem whole_orbit (sz : p-1 = e*b) (d : e ∣ i) (pb : 0 < b)
    (nz : pairFourier X i ≠ 0) {k : ℕ} (co : k.Coprime b) :
    pairFourier X (k*i) ≠ 0 := by
  let f := fun z : Steps p => fun _ : Unit => (pairs X z.toMul.val : ℂ)
  have hf : Rational f := by
    intro z _
    exact ⟨(pairs X z.toMul.val : ℚ),by simp [f]⟩
  have sm (r : ℕ) : r • (-(mode p i)) = -(mode p (r*i)) := by
    ext z
    rw [AddChar.nsmul_apply,AddChar.neg_apply,AddChar.neg_apply,mode,mode,
      AddChar.nsmul_apply,AddChar.nsmul_apply,← pow_mul,mul_comm i r]
  have killed : b • (-(mode p i)) = 0 := by
    have m : b*i ≡ 0 [MOD p-1] := by
      rw [Nat.modEq_zero_iff_dvd,sz]
      obtain ⟨r,rfl⟩ := d
      exact ⟨r,by ring⟩
    rw [sm,modes_congr m,mode,zero_nsmul]
    exact neg_eq_of_add_eq_zero_left (zero_add _)
  have a := Binary.survives hf pb killed (i:=()) nz co
  rw [sm] at a
  exact a

theorem visible_layer (prime : q.Prime) (sz : p-1 = e*q^a) (pe : 0 < e)
    (d : e ∣ i) (nd : ¬e*q ∣ i) (nz : Midpoint.B X i ≠ 0) (zero : Midpoint.B X 0 ≠ 0)
    (n : ℕ) (pos : 0 < n) (dn : e ∣ n) : ∃ j, Midpoint.B X j ≠ 0 ∧ Active X (specialize p) (n+j) := by
  obtain ⟨j,k,hj,co,hk⟩ := link_exponents (a:=a) prime pe d nd dn
  have z : 0 < i := Nat.pos_of_ne_zero (fun h => nd (h.symm ▸ dvd_zero _))
  have hit := whole_orbit sz d (pow_pos prime.pos a) (moment_detect z nz) co
  rw [← sz] at hk
  have np : 0 < n+j := by omega
  refine ⟨j,by rcases hj with rfl|rfl <;> assumption,realized np ?_⟩
  unfold pairFourier at *
  rw [modes_congr hk]
  exact hit


theorem quotient_six (hp : Odd p) (prime : q.Prime) (oq : Odd q)
    (nu : u ≠ 0) (ho : Odd (orderOf u)) (ns : u^2 ≠ 1)
    (sz : p-1 = 2*orderOf u*q^a)
    (bound : 2*(ones v).card < p)
    (sym : ∀ c : ZMod p, let X := move (ones v) c
       (∑ x ∈ X, x) = 0 → dilate u X = X)
    (nt : t ≠ 0) (ot : orderOf t = 2*orderOf u*q)
    (change : ∃ d, pairs (ones v) (t*d) ≠ pairs (ones v) d)
    (w : ZMod p → Bool) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  by_cases h : (ones v).card ≤ 6
  · exact minority (by decide) (by decide) (.inl h)
  obtain ⟨i,bi,ti⟩ := period_witness (by omega) nt change
  have nd : ¬2*orderOf u*q ∣ i := by rwa [← ot,orderOf_dvd_iff_pow_eq_one]
  have pe : 0 < 2*orderOf u := by obtain ⟨l,hl⟩ := ho;omega
  have test (c : ZMod p) (cz : (∑ x ∈ move (ones v) c, x) = 0) :
      Solves (move (ones v) c) := by
    intro Y ct pc ce
    have sx := sym c cz
    have nz : Midpoint.B (move (ones v) c) i ≠ 0 := by rwa [move_B]
    have div := scalar_dvd (MirrorBits.nonzero_two hp) nu ho sx nz
    apply by_single_symmetry (specialize p) ct pc ce nu ns sx
    intro n en lo _ un
    exact visible_layer prime sz pe div nd nz (pc.aligned ce).unit n (by omega)
      (shift_odd_div ho (orderOf_dvd_iff_pow_eq_one.mpr un) en)
  have finish {y} (tie : Tie6 v y) : v ∈ views y := by
    apply use_shift hp tie _ (by omega) bound test
    obtain ⟨x,hx,wx,px,cx,c,xc⟩ := center_word v (by omega) (by omega)
    have tx : Tie6 x y := ⟨wx.trans tie.same,no_tie hp x,(view_eq hx _).trans tie.eq⟩
    have sx : dilate u (ones x) = ones x := by rw [xc] at cx ⊢;exact sym c cx
    obtain ⟨d,hd⟩ := effective_alignment hp nu ho prime oq sz sx tx
    exact ⟨d,by rwa [px] at hd⟩
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun hv => view_eq hv _⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with e|e
  · exact finish ⟨e,no_tie hp _,eq⟩
  have f := finish (y := flip w) ⟨e,no_tie hp _,eq.trans (view_eq (complement w) 6).symm⟩
  exact cap p _ _ ((view_eq f _).trans (view_eq (complement w) _))

assert_kernel_only whole_orbit
assert_kernel_only visible_layer
assert_kernel_only quotient_six
#print axioms quotient_six
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
