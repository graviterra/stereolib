import TetraStereo.Combinatorics.HexagonHydrogenShells

/-!
# Exact real interpretation of contact minima

The certificate checks non-parent and nonbonded contacts separately.
The minimum for different-parent hydrogens includes a realizing pair,
so the strict inequality at each threshold has an exact converse.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

def checkCC (g : Template) : Bool :=
  g.sites.all fun p => g.sites.all fun q =>
    decide (sq (p-q) = 0 ∨ sq (p-q) = 27 ∨ 27*28224 < 23716*sq (p-q))

def checkCH (g : Template) (hs : Caps) : Bool :=
  hs.all fun h => g.sites.all fun q =>
    decide ((h.1=q ∧ closeSq h.1 q h.2 q 109 154 = 320787) ∨
      27*34596 < closeSq h.1 q h.2 q 109 154)

def checkHH (hs : Caps) (m : ℤ) : Bool :=
  hs.all fun h => hs.all fun k =>
    decide (h.1=k.1 ∨ m ≤ closeSq h.1 k.1 h.2 k.2 109 109)

def checkHit (hs : Caps) (m : ℤ) : Bool :=
  hs.any fun h => hs.any fun k =>
    decide (sq (h.1-k.1) ≠ 0 ∧ closeSq h.1 k.1 h.2 k.2 109 109 = m)

structure Witness (C : V → Prop) (H : V → V → Prop) (m : ℝ) : Prop where
  occupied : OccupiedShells C H
  parent : ∀ {p x}, H p x → C p
  carbon : ∀ {p q}, C p → C q → gap p q = 0 ∨ gap p q = 23716 ∨ 28224 < gap p q
  mixed : ∀ {p x q}, H p x → C q → (p=q ∧ gap x q = 11881) ∨ 34596 < gap x q
  lower : ∀ {p x q y}, H p x → H q y → p ≠ q → m ≤ gap x y
  hit : ∃ p x q y, H p x ∧ H q y ∧ p ≠ q ∧ gap x y = m

variable {C : V → Prop} {H : V → V → Prop} {d cc ch hh : ℝ}

theorem Witness.screen_iff (h : Witness C H d) (hc : cc ≤ 28224) (hx : ch ≤ 34596) :
    Screen C H cc ch hh ↔ hh < d := by
  constructor
  · intro G
    obtain ⟨_,_,_,_,hp,hq,he,rfl⟩ := h.hit
    exact G.hydrogen hp hq he
  · intro hd
    refine ⟨h.occupied.shells.saturated, ?_, ?_, ?_⟩
    · intro p q hp hq
      rcases h.carbon hp hq with h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (lt_of_le_of_lt hc h))
    · intro p x q hp hq
      rcases h.mixed hp hq with h|h
      · exact .inl h.2
      · exact .inr (lt_of_le_of_lt hx h)
    · intro p x q y hp hq he
      exact lt_of_lt_of_le hd (h.lower hp hq he)

theorem Witness.no_double (h : Witness C H d) {p u : V} (hu : ‖u‖^2 = 1)
    (hc : C (p+u)) : ¬ H p (tip p u) := by
  intro hh'
  have he : gap (tip p u) (p+u) = 2025 := by
    rw [gap,tip,show (154:ℝ) • ((p + (109/154:ℝ) • u) - (p+u)) = (-45:ℝ) • u by module,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hu]
    norm_num
  rcases h.mixed hh' hc with h'|h'
  · linarith only [h'.2,he]
  · linarith only [h',he]

variable {a b c : V} {g : Template} {hs : Caps} {rows : Rows} {m : ℤ}

theorem checked_witness (T : Tetra a b c) (O : V) (e : Exact g)
    (h : checkRows g hs rows = true) (hc : checkCC g = true) (hx : checkCH g hs = true)
    (hy : checkHH hs m = true) (hz : checkHit hs m = true) :
    Witness (carbons O a b c g) (hydrogens O a b c hs) ((m:ℝ)/27) := by
  refine ⟨check_shells T O e h, check_parents h, ?_, ?_, ?_, ?_⟩
  · simp only [checkCC,List.all_eq_true,decide_eq_true_eq] at hc
    intro p q hp hq
    obtain ⟨r,hr,rfl⟩ := hp
    obtain ⟨s,ht,rfl⟩ := hq
    rw [close_carbon T]
    rcases hc r hr s ht with h|h|h
    · rw [h]; norm_num
    · rw [h]; norm_num
    have h' : (27:ℝ)*28224 < 23716*(sq (r-s):ℝ) := by exact_mod_cast h
    exact .inr (.inr (by linarith only [h']))
  · simp only [checkCH,List.all_eq_true,decide_eq_true_eq,closeSq] at hx
    intro p x q hp hq
    obtain ⟨r,hr,rfl,rfl⟩ := hp
    obtain ⟨s,ht,rfl⟩ := hq
    have e' := gap_pm T O (mix r.1 r.2 109) (mix s s 154)
    rw [carbon_pm] at e'
    rw [e']
    rcases hx r hr s ht with ⟨hp,hm⟩|hm
    · rw [hm,hp]; norm_num
    have h' : (27:ℝ)*34596 < (sq (mix r.1 r.2 109 - mix s s 154):ℝ) := by
      exact_mod_cast hm
    exact .inr (by linarith only [h'])
  · simp only [checkHH,List.all_eq_true,decide_eq_true_eq,closeSq] at hy
    intro p x q y hp hq hn
    obtain ⟨r,hr,rfl,rfl⟩ := hp
    obtain ⟨s,ht,rfl,rfl⟩ := hq
    rcases hy r hr s ht with hh'|hm
    · exact (hn (by rw [hh'])).elim
    rw [gap_pm T]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by norm_num)
  · simp only [checkHit,List.any_eq_true,decide_eq_true_eq,closeSq] at hz
    obtain ⟨r,hr,s,ht,hn,hm⟩ := hz
    refine ⟨_,_,_,_,⟨r,hr,rfl,rfl⟩,⟨s,ht,rfl,rfl⟩,distinct_points T O hn,?_⟩
    rw [gap_pm T,hm]

assert_kernel_only Witness.screen_iff
assert_kernel_only Witness.no_double
assert_kernel_only checked_witness

end
end TetraStereo.Combinatorics.HexagonHydrogen
