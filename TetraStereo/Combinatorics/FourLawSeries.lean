import TetraStereo.Combinatorics.FourLawSeriesSupport
import TetraStereo.Combinatorics.FourLawSeriesBinary

/-! A centered binary set with no reflection or order-three symmetry cannot
satisfy both the narrow pair spectrum and the excluded triple moments.
This argument uses no comparison word. -/
namespace TetraStereo.Four.Series
noncomputable section
open Finset PowerSeries
set_option maxHeartbeats 2500000

variable {p : ℕ} [Fact p.Prime]

theorem sparse_binary {s : Finset (ZMod p)} (twelve : 12 ∣ p-1)
    (hs : (s.card : ZMod p) ≠ 0) (big : 6 < p) (h : Clean p (jet s))
    (one : coeff 1 (jet s) ≠ 0)
    (two : coeff 2 (jet s) = 0) (three : coeff 3 (jet s) = 0) : False := by
  obtain ⟨four,five⟩ := low_clean big h two three
  obtain ⟨a,g,c,sp,eq,clear,low⟩ := normalize h
  have sh : Shape p a := by
    refine ⟨c,?_,?_,clear⟩
    · rwa [low 1 (by decide)]
    intro i hi le
    rw [low i (by omega)]
    rcases (show i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl
    · exact two
    · exact three
    · exact four
    · exact five
  have gap (n : ℕ) (hn : n ≤ p-4) (bad : 2 < n%12) : Midpoint.S s n = 0 := by
    have z : coeff n (jet s) = 0 := by
      rw [eq,coeff_mul]
      refine sum_eq_zero fun ⟨i,j⟩ hij => ?_
      rw [mem_antidiagonal] at hij
      dsimp at hij ⊢
      by_cases u : j%12 = 0
      · have z : coeff i a = 0 := by
          by_contra ne
          have := sh.support twelve i (by omega) (by omega) ne
          omega
        rw [z,zero_mul]
      rw [sp j u,mul_zero]
    rw [← jet_coeff hs (by omega : n < p),z,zero_mul,zero_mul]
  apply mul_ne_zero (mul_ne_zero one (fact_nz (show 1 < p by omega))) hs
  rw [jet_coeff hs (by omega),binary s twelve gap]

theorem rigid (X : Finset (ZMod p)) (pos : 0 < X.card) (small : 2*X.card < p)
    (twelve : 12 ∣ p-1) (center : ∑ a ∈ X, a = 0)
    (asym3 : ∃ h : ZMod p, IsPrimitiveRoot h 3 ∧ X ≠ Midpoint.dilate h X)
    (asym2 : X ≠ Midpoint.refl X)
    (hpairs : ∀ n : ℕ, 0<n → n<p → n%12 ≠ 0 → n%12 ≠ 2 → n%12 ≠ 10 → Midpoint.B X n = 0)
    (htriples : ∀ n : ℕ, 0<n → n<p → ((n%2=1 ∧ n%3 ≠ 0) ∨ n%12=6) →
      ∀ i : ℕ, i<n → (∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, (a-b)^(n-i)*(c-b)^i) = 0) : False := by
  have hs := nz _ pos (show X.card < p by omega)
  have big : 6 < p := by omega
  have pair (n : ℕ) (hn : 0 < n) (lt : n < p) (b : Ban n) : Midpoint.B X n = 0 :=
    hpairs n hn lt b.1 b.2.1 b.2.2
  have test (n : ℕ) (hn : 0 < n) (lt : n < p) (b : OddBan n) : Test X n :=
    htriples n hn lt (Or.inl b)
  have h : Clean p (jet X) := by
    simpa [Midpoint.move] using jet_clean hs pair test 0
  have cen : coeff 1 (jet X) = 0 := by simp [jet,Midpoint.S,center]
  obtain ⟨r,d,rb,db,ro,dt,nr,nd,fr,fd⟩ := first_indices pos (by omega) asym3 asym2
  obtain ⟨n2,_⟩ := first_pair h cen (by omega : r+d < p) ro dt nr nd fr fd
  have six := test_triple hs 6 (by decide) big (htriples 6 (by decide) big (Or.inr rfl))
  have two : (2:ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega : 2<p)
  let e : ZMod p := -3*coeff 3 (jet X)/(2*coeff 2 (jet X))
  obtain ⟨a,b⟩ := PrimeEvidence.correction two n2 (sixth big h cen six)
  have ne : e ≠ 0 := by
    intro bad
    change e^2 = _ at a
    rw [bad,zero_pow (by decide : 2 ≠ 0)] at a
    exact mul_ne_zero (neg_ne_zero.mpr two) n2 a.symm
  obtain ⟨m1,m2,m3⟩ := translate_low hs big center e a b
  apply sparse_binary twelve (by rwa [Midpoint.move_size]) big (jet_clean hs pair test e) _ m2 m3
  rwa [m1]

assert_kernel_only rigid
#print axioms rigid

end
end TetraStereo.Four.Series
