import TetraStereo.Gaussian.ShearWords
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Graviterra — a uniform boundary estimate for three weighted readings

Choose a coordinate having largest absolute weight, and orient it increasingly.
With the other two coordinates fixed, the score varies by this constant increment
as the number of occupied slots changes. In a strip of width 3N increments its
count is determined by its residue modulo 3N. Encoding each fixed-size subset by
a central-binomial alphabet gives a direct estimate, with no probability axiom.
-/

noncomputable section
namespace Graviterra.Shear
open Finset

/-- The square estimate from Graviterra's earlier SevenClosure.central,
included here so the isolated replay needs no external local modules. -/
theorem central_square (h : ℕ) :
    (2*h+1) * h.centralBinom^2 ≤ 16^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (h+1)^2 by positivity)
    calc
      _ = (2*h+3) * ((h+1)*(h+1).centralBinom)^2 := by ring
      _ = (4*((2*h+3)*(2*h+1))) * ((2*h+1)*h.centralBinom^2) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (16*(h+1)^2) * (16^h) := by
        apply Nat.mul_le_mul _ ih
        nlinarith
      _ = _ := by ring

theorem central_scale (N : ℕ) : N^2 * (N^4).centralBinom ≤ 2^(2*N^4) := by
  have hs : (N^2 * (N^4).centralBinom)^2 ≤ (2^(2*N^4))^2 := by
    calc
      _ = N^4 * (N^4).centralBinom^2 := by ring
      _ ≤ (2*N^4+1) * (N^4).centralBinom^2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 16^(N^4) := central_square _
      _ = _ := by rw [pow_mul, ← pow_mul, Nat.mul_comm (N^4), pow_mul]; rfl
  by_contra! h
  exact (not_lt_of_ge hs) (Nat.pow_lt_pow_left h (by decide))

abbrev Color := Bool × Bool

/-- General form after choosing the dominant bit. This also permits a
constant score and arbitrary relabelings of the eight monomials. -/
structure Score where
  orient : Site ≃ Site
  gap : ℝ
  rest : Color → ℝ
  nonneg : 0 ≤ gap
  osc : ∀ x y, rest x ≤ rest y + 2*gap

namespace Score
variable (s : Score) {m : ℕ}

def site (x : Site) : ℝ :=
  (if (s.orient x).1 then s.gap else 0) + s.rest (s.orient x).2

def value (x : Word m) : ℝ := ∑ i, s.site (x i)

def bits (x : Word m) : Finset (Fin m) := univ.filter fun i => (s.orient (x i)).1

def colors (x : Word m) : Fin m → Color := fun i => (s.orient (x i)).2

lemma site_le (x y : Site) : s.site x ≤ s.site y + 3*s.gap := by
  unfold site
  split_ifs <;> linarith only [s.nonneg, s.osc (s.orient x).2 (s.orient y).2]

lemma value_le (y x : Word m) {N : ℕ} (h : (changed y x).card ≤ N) :
    s.value x ≤ s.value y + (3*N : ℕ) * s.gap := by
  have hle (i : Fin m) :
      s.site (x i) - s.site (y i) ≤ if y i ≠ x i then 3 * s.gap else 0 := by
    split
    · exact sub_le_iff_le_add'.mpr (s.site_le _ _)
    · rename_i e; simp [not_ne_iff.mp e]
  have hsum := Finset.sum_le_sum (s := univ) (fun i _ => hle i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  change s.value x - s.value y ≤ ((changed y x).card : ℝ) * (3 * s.gap) at hsum
  have hn := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : ((changed y x).card : ℝ) ≤ N)
    s.nonneg
  push_cast
  linarith only [hn, hsum]

lemma value_eq (x : Word m) :
    s.value x = ((s.bits x).card : ℝ) * s.gap + ∑ i, s.rest (s.colors x i) := by
  simp only [value, site, colors, bits, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

lemma ext_word {x y : Word m} (hc : s.colors x = s.colors y) (hb : s.bits x = s.bits y) :
    x = y := by
  funext i
  apply s.orient.injective
  refine Prod.ext ?_ (congrFun hc i)
  have h : i ∈ s.bits x ↔ i ∈ s.bits y := by rw [hb]
  exact Bool.eq_iff_iff.mpr (by simpa only [bits, Finset.mem_filter, Finset.mem_univ, true_and] using h)

/-- The boundary strip for upper-step convention. -/
abbrev Band (s : Score) (m N : ℕ) (t : ℝ) :=
  {x : Word m // t ≤ s.value x ∧ s.value x < t + (3*N : ℕ) * s.gap}

variable {N : ℕ} {t : ℝ}

lemma count_lt (x y : s.Band m N t) (hc : s.colors x.val = s.colors y.val) :
    (s.bits x.val).card < (s.bits y.val).card + 3*N := by
  by_contra! h
  have h' := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h : (((s.bits y.val).card + 3*N : ℕ) : ℝ) ≤ (s.bits x.val).card) s.nonneg
  rw [Nat.cast_add] at h'
  have lo := y.property.1
  have hi := x.property.2
  rw [value_eq] at lo
  rw [value_eq, hc] at hi
  linarith only [lo, hi, h']

lemma count_eq (x y : s.Band m N t) (hc : s.colors x.val = s.colors y.val)
    (hr : (s.bits x.val).card ≡ (s.bits y.val).card [MOD 3*N]) :
    (s.bits x.val).card = (s.bits y.val).card :=
  le_antisymm (hr.le_of_lt_add (s.count_lt x y hc))
    (hr.symm.le_of_lt_add (s.count_lt y x hc.symm))

end Score

section
variable {h : ℕ}

/-- Inject each fixed-cardinality layer into an alphabet of central-binomial size. -/
def encodeLayer (h k : ℕ) :
    (univ : Finset (Fin (2*h))).powersetCard k ↪ Fin h.centralBinom := by
  refine Classical.choice (Function.Embedding.nonempty_of_card_le ?_)
  rw [Fintype.card_coe, Fintype.card_fin, card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.choose_le_centralBinom _ _

def layer (x : Finset (Fin (2*h))) : Fin h.centralBinom :=
  encodeLayer h x.card ⟨x, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩

theorem layer_inj {x y : Finset (Fin (2*h))} (hc : x.card = y.card) (he : layer x = layer y) :
    x = y := by
  have aux (k : ℕ) (x y : Finset (Fin (2*h))) (hx : x.card = k) (hy : y.card = k)
      (e : layer x = layer y) : x = y := by
    have lift (z : Finset (Fin (2*h))) (hz : z.card = k) :
        layer z = encodeLayer h k ⟨z, mem_powersetCard.mpr ⟨subset_univ _, hz⟩⟩ := by
      cases hz
      rfl
    rw [lift x hx, lift y hy] at e
    exact congrArg Subtype.val ((encodeLayer h k).injective e)
  exact aux _ x y hc rfl he

end

namespace Score

theorem band_card (s : Score) (h : ℕ) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    Nat.card (s.Band (2*h) N t) ≤ 4^(2*h) * (3*N * h.centralBinom) := by
  let f : s.Band (2*h) N t → (Fin (2*h) → Color) × Fin (3*N) × Fin h.centralBinom :=
    fun x => (s.colors x.val, ⟨(s.bits x.val).card % (3*N), Nat.mod_lt _ (by positivity)⟩,
      layer (s.bits x.val))
  have inj : Function.Injective f := by
    intro x y e
    have hc : s.colors x.val = s.colors y.val := congrArg Prod.fst e
    have hr : (s.bits x.val).card ≡ (s.bits y.val).card [MOD 3*N] :=
      congrArg (fun z : (Fin (2*h) → Color) × Fin (3*N) × Fin h.centralBinom => z.2.1.val) e
    have he : layer (s.bits x.val) = layer (s.bits y.val) := congrArg (fun z => z.2.2) e
    exact Subtype.ext (s.ext_word hc (layer_inj (s.count_eq x y hc hr) he))
  have cc : Nat.card Color = 4 := by simp [Color, Nat.card_eq_fintype_card]
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, cc] using
    Nat.card_le_card_of_injective f inj

/-- At the original two scales, at most 3/N of all word coordinates lie
in the boundary strip, uniformly in the orientation, weights and threshold. -/
theorem strip (s : Score) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    N * Nat.card (s.Band (2*N^4) N t) ≤ 3 * 8^(2*N^4) := by
  calc
    _ ≤ N * (4^(2*N^4) * (3*N * (N^4).centralBinom)) :=
      Nat.mul_le_mul_left _ (s.band_card (N^4) hN t)
    _ = 3 * (4^(2*N^4) * (N^2 * (N^4).centralBinom)) := by ring
    _ ≤ 3 * (4^(2*N^4) * 2^(2*N^4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (central_scale N))
    _ = _ := by rw [← mul_pow]; norm_num

end Score

#print axioms central_scale
#print axioms Score.value_le
#print axioms Score.count_eq
#print axioms Score.strip

end Graviterra.Shear
end
