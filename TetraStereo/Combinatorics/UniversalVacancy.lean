import TetraStereo.Combinatorics.DiamondClearance

/-!
# Carbon–hydrogen and hydrogen–hydrogen clearance on the diamond lattice

Each parent fills every edge to a vacant lattice site with a hydrogen.
Squared distances use the Gram convention of DiamondContact, three
times the squared physical distance in pm². There is no connectedness
or finiteness assumption here.
-/
namespace TetraStereo.Combinatorics.Universal.Vacancy
open DiamondContact DiamondClearance
variable {p q r : Point} {S : Set Point}

theorem adjacent (e : edge p q) : gram (p-q) = 3 := by
  rcases e with ⟨i,h|h⟩
  · rw [h,cartesian]; fin_cases i <;> decide
  · rw [← neg_sub q p,h,cartesian]; fin_cases i <;> decide

private theorem jump (n : ℤ) : n^2 = n ∨ n+2 ≤ n^2 := by
  rcases lt_trichotomy n 0 with h|h|h
  · right; nlinarith [show n ≤ -1 by omega]
  · left; rw [h]; decide
  by_cases e : n = 1
  · left; rw [e]; decide
  right; nlinarith [show 2 ≤ n by omega]

theorem apart (hp : site p) (hq : site q) (ne : p ≠ q) (no : ¬ edge p q) :
    8 ≤ gram (p-q) := by
  have go (x y : Point) (hx : site x) (hy : site y) (h : level x ≤ level y)
      (diff : y ≠ x) (hn : ¬edge x y) : 8 ≤ gram (y-x) := by
    let z := y-x
    have l : level z = level y - level x := by simp [z,level,Finset.sum_sub_distrib]
    have hl : level z = 0 ∨ level z = 1 := by unfold site at hx hy; omega
    change 8 ≤ 4 * (∑ j, (z j)^2) - level z^2
    by_contra! bad
    have hb : (∑ j, (z j)^2) < level z + 2 := by
      rcases hl with e|e <;> rw [e] at bad ⊢ <;> norm_num at bad <;> omega
    have small (i : Fin 4) : z i = 0 ∨ z i = 1 := by
      have he : ∑ j, ((z j)^2 - z j) < 2 := by
        rw [Finset.sum_sub_distrib]
        unfold level at hb
        omega
      have ht := Finset.single_le_sum (f := fun j => (z j)^2 - z j)
        (fun j _ => by change 0 ≤ (z j)^2 - z j; have := jump (z j); omega) (Finset.mem_univ i)
      change (z i)^2 - z i ≤ ∑ j, ((z j)^2 - z j) at ht
      have hu := jump (z i)
      have hz : z i ^ 2 = z i := by omega
      by_contra! hnz
      have hj : z i ≤ -1 ∨ 2 ≤ z i := by omega
      rcases hj with hj|hj <;> nlinarith
    have pos : ∃ i, z i = 1 := by
      by_contra! zero
      exact diff (sub_eq_zero.mp (funext fun i => (small i).resolve_right (zero i)))
    obtain ⟨i,hi⟩ := pos
    apply hn
    refine ⟨i,Or.inr ?_⟩
    change z = axis i
    have a := small 0
    have b := small 1
    have c := small 2
    have d := small 3
    simp only [level,Fin.sum_univ_four] at hl
    funext j
    fin_cases i <;> fin_cases j <;> simp [axis] at hi ⊢ <;> omega
  rcases le_total (level q) (level p) with h|h
  · exact go q p hq hp h ne (fun ⟨i,e⟩ => no ⟨i,e.symm⟩)
  have k := go p q hp hq h ne.symm no
  rw [show gram (p-q) = gram (q-p) by
    simp only [cartesian,Pi.sub_apply]; ring]
  exact k

def ch (p r q : Point) := gram (hydrogen p r - (fun i => 154 * q i))

theorem interpolate (e : edge p r) :
    ch p r q = 6930 * gram (p-q) + 16786 * gram (r-q) - 14715 := by
  have eq : ch p r q = 6930 * gram (p-q) + 16786 * gram (r-q) - 4905 * gram (p-r) := by
    simp only [ch,cartesian,Pi.sub_apply,hydrogen]
    ring
  rw [eq,adjacent e]; ring

theorem common (hp : site p) (hq : site q) (hr : site r)
    (a : edge p r) (b : edge q r) (ne : p ≠ q) : ch p r q = 91083 := by
  have eq := one_gap hp hq hr a b ne
  have br : edge r q := by obtain ⟨i,e⟩ := b; exact ⟨i,e.symm⟩
  rw [interpolation a b,adjacent br,adjacent a,
    show gram (r-r) = 0 by simp [cartesian]] at eq
  rw [interpolate a,adjacent br]
  omega

def CarbonHydrogen (S : Set Point) (b : ℤ) :=
  ∀ ⦃p r q⦄, Cap S p r → q ∈ S → p ≠ q → b < ch p r q

theorem ch_iff (hs : ∀ x ∈ S, site x) {b : ℤ} (lo : 91083 ≤ b) (hi : b < 140363) :
    CarbonHydrogen S b ↔ Unshared S := by
  constructor
  · intro h p q r a c
    by_contra ne
    have ht := h a c.1 ne
    rw [common (hs p a.1) (hs q c.1) a.2.1 a.2.2.2 c.2.2.2 ne] at ht
    omega
  intro h p r q a hq ne
  obtain ⟨hp,hr,nr,e⟩ := a
  have nrq : ¬edge r q := by
    rintro ⟨i,eq⟩
    exact ne (h ⟨hp,hr,nr,e⟩ ⟨hq,hr,nr,⟨i,eq.symm⟩⟩)
  have k := apart hr (hs q hq) (fun z => nr (z.symm ▸ hq)) nrq
  have l : 3 ≤ gram (p-q) := by
    by_cases edgepq : edge p q
    · exact (adjacent edgepq).ge
    have := apart (hs p hp) (hs q hq) ne edgepq
    omega
  rw [interpolate e]
  omega

theorem hh_iff (hs : ∀ x ∈ S, site x) {b : ℤ} (lo : 16200 ≤ b) (hi : b < 106968) :
    Clearance S (b < ·) ↔ Unshared S := by
  constructor
  · intro h p q r a c
    by_contra ne
    have ht := h a c ne
    rw [one_gap (hs p a.1) (hs q c.1) a.2.1 a.2.2.2 c.2.2.2 ne] at ht
    omega
  exact fun h _ _ _ _ a c ne =>
    lt_of_lt_of_le hi ((clearance_iff_unshared hs).mpr h a c ne)

/-- At the exact model thresholds either contact test alone suffices. -/
theorem redundancy (hs : ∀ x ∈ S, site x) :
    (CarbonHydrogen S (3*30361) ↔ Unshared S) ∧
    (Clearance S (fun g => 3*184^2 < g) ↔ Unshared S) :=
  ⟨ch_iff hs (by decide) (by decide),hh_iff hs (by decide) (by decide)⟩

assert_kernel_only apart
assert_kernel_only common
assert_kernel_only ch_iff
assert_kernel_only hh_iff
assert_kernel_only redundancy
end TetraStereo.Combinatorics.Universal.Vacancy
