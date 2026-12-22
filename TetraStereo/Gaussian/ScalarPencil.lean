import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Graviterra — sharp total variation under scalar specialization

For a pencil P(a) = A - a J the domain may be any distinguished subspace,
including a product of old relations. The two dimensions below are used on
distinguished spaces only. Outside that family they can be extended monotonically
by taking suprema of the ranks of distinguished subspaces contained in each space.
The rank-nullity assumption is restricted to distinguished domains.
-/

noncomputable section
namespace Graviterra.ScalarPencil

variable {K X Y : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

variable (A J : X →ₗ[K] Y)

def pencil (a : K) : X →ₗ[K] Y := A - a • J

def part (V : Submodule K X) (a : K) : Submodule K X :=
  V ⊓ LinearMap.ker (pencil A J a)

def block (V : Submodule K X) (s : Finset K) : Submodule K X :=
  s.sup (part A J V)

/-- The assumptions are just monotonicity, closure and rank-nullity. -/
structure Data where
  good : Submodule K X → Prop
  r : Submodule K X → ℝ
  u : Submodule K Y → ℝ
  mono_r : Monotone r
  mono_u : Monotone u
  zero : u ⊥ = 0
  bot : good ⊥
  top : good ⊤
  sup : ∀ {S T}, good S → good T → good (S ⊔ T)
  ker : ∀ {S}, good S → ∀ a, good (part A J S a)
  nullity : ∀ {S}, good S → ∀ a,
    r S = r (part A J S a) + u (S.map (pencil A J a))

variable {A J} (D : Data A J)

lemma part_apply {a b : K} {V : Submodule K X} {x : X} (hx : x ∈ part A J V a) :
    pencil A J b x = (a - b) • J x := by
  have h := LinearMap.mem_ker.mp hx.2
  simp only [pencil, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at h
  simp only [pencil, LinearMap.sub_apply, LinearMap.smul_apply, h, sub_smul]

lemma map_part_le (a b : K) (V : Submodule K X) :
    (part A J V a).map (pencil A J b) ≤ (part A J V a).map J := by
  rintro _ ⟨x, hx, rfl⟩
  rw [part_apply hx]
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hx)

lemma map_part_eq {a b : K} (hne : a ≠ b) (V : Submodule K X) :
    (part A J V a).map (pencil A J b) = (part A J V a).map J := by
  refine le_antisymm (map_part_le a b V) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz : (a - b) ≠ 0 := sub_ne_zero.mpr hne
  have h : (a - b) • J x ∈ (part A J V a).map (pencil A J b) := by
    rw [← part_apply hx]
    exact Submodule.mem_map_of_mem hx
  simpa only [inv_smul_smul₀ hz] using Submodule.smul_mem _ (a - b)⁻¹ h

lemma block_le (V : Submodule K X) (s : Finset K) : block A J V s ≤ V :=
  Finset.sup_le fun _ _ => inf_le_left

lemma map_block_le (b : K) (V : Submodule K X) (s : Finset K) :
    (block A J V s).map (pencil A J b) ≤ (block A J V s).map J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert a s _ ih =>
    simp only [block, Finset.sup_insert, Submodule.map_sup]
    exact sup_le_sup (map_part_le a b V) ih

lemma map_block_eq {b : K} {s : Finset K} (hb : b ∉ s) (V : Submodule K X) :
    (block A J V s).map (pencil A J b) = (block A J V s).map J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert a s _ ih =>
    rw [Finset.mem_insert, not_or] at hb
    simp only [block, Finset.sup_insert, Submodule.map_sup, map_part_eq (A := A) (J := J) (Ne.symm hb.1) V]
    exact congrArg ((part A J V a).map J ⊔ ·) (ih hb.2)

lemma block_good {V : Submodule K X} (hV : D.good V) (s : Finset K) :
    D.good (block A J V s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [block, Finset.sup_empty] using D.bot
  | @insert a s _ ih =>
    rw [block, Finset.sup_insert]
    exact D.sup (D.ker hV a) ih

/-- Charge a single exceptional value to the increase of the J-image.
W is built from previous kernels, using parameters different from a. -/
lemma charge {W V : Submodule K X} {a b : K} (hW : D.good W) (hV : D.good V)
    (hle : W ≤ V) (ha : W.map (pencil A J a) = W.map J)
    (hb : W.map (pencil A J b) ≤ W.map J) :
    D.u (W.map J) + (D.r (part A J V a) - D.r (part A J V b)) ≤
      D.u ((W ⊔ part A J V a).map J) := by
  let S := W ⊔ part A J V a
  have hs : D.good S := D.sup hW (D.ker hV a)
  have hsv : S ≤ V := sup_le hle inf_le_left
  have hpart : part A J S a = part A J V a :=
    le_antisymm (inf_le_inf_right _ hsv) (le_inf le_sup_right inf_le_right)
  have hea : S.map (pencil A J a) = W.map J := by
    refine le_antisymm ?_ (ha ▸ Submodule.map_mono le_sup_left)
    rw [show S = W ⊔ part A J V a from rfl, Submodule.map_sup, ha]
    refine sup_le le_rfl ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker.mp hx.2]
    exact Submodule.zero_mem _
  have heb : S.map (pencil A J b) ≤ S.map J := by
    simp only [S, Submodule.map_sup]
    exact sup_le_sup hb (map_part_le a b V)
  have h1 := D.nullity hs a
  rw [hpart, hea] at h1
  have h2 := D.mono_r (show part A J S b ≤ part A J V b from inf_le_inf_right _ hsv)
  change _ ≤ D.u (S.map J)
  linarith only [h1, h2, D.mono_u heb, D.nullity hs b]

/-- Once the smaller domain has been treated, continue with any larger domain. -/
theorem accumulate {V W : Submodule K X} (hV : D.good V) (hW : D.good W)
    (hle : W ≤ V) {s : Finset K} (b : K)
    (ha : ∀ a ∈ s, W.map (pencil A J a) = W.map J)
    (hb : W.map (pencil A J b) ≤ W.map J) :
    D.u (W.map J) + ∑ a ∈ s, (D.r (part A J V a) - D.r (part A J V b)) ≤
      D.u ((W ⊔ block A J V s).map J) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert a s hn ih =>
    have hh := ih fun c hc => ha c (Finset.mem_insert_of_mem hc)
    have he := ha a (Finset.mem_insert_self _ _)
    have hs := charge D (a := a) (b := b) (D.sup hW (block_good D hV s)) hV
      (sup_le hle (block_le V s))
      (by rw [Submodule.map_sup, Submodule.map_sup, he, map_block_eq hn V])
      (by rw [Submodule.map_sup, Submodule.map_sup]
          exact sup_le_sup hb (map_block_le b V s))
    have ins : W ⊔ block A J V (insert a s) =
        (W ⊔ block A J V s) ⊔ part A J V a := by
      simp only [block, Finset.sup_insert, sup_assoc, sup_comm]
    rw [Finset.sum_insert hn, ins]
    linarith only [hh, hs]

theorem bound {V : Submodule K X} (hV : D.good V) (s : Finset K) (b : K) :
    (∑ a ∈ s, (D.r (part A J V a) - D.r (part A J V b))) ≤
       D.u ((block A J V s).map J) := by
  simpa [D.zero] using
    (accumulate D hV D.bot bot_le (s := s) b (by simp) (by simp))

/-- Separate budgets would lose a factor of two. Nesting the domains
makes them draw from a single budget. -/
theorem mixed {V : Submodule K X} (hV : D.good V) (s t : Finset K)
    (hst : Disjoint s t) (b c : K) :
    (∑ a ∈ s, (D.r (part A J V a) - D.r (part A J V b))) +
    (∑ a ∈ t, (D.r (part A J ⊤ a) - D.r (part A J ⊤ c))) ≤
      D.u (LinearMap.range J) := by
  have h := accumulate D D.top (block_good D hV s) le_top (s := t) c
    (fun a ha => map_block_eq (Finset.disjoint_right.mp hst ha) V)
    (map_block_le c V s)
  exact ((add_le_add (bound D hV s b) le_rfl).trans h).trans
    (D.mono_u LinearMap.map_le_range)

/-- Any value occurring along an infinite injective family minimizes
the kernel rank. This is used on the orbit of the hidden scalar. -/
theorem minimum_orbit {V : Submodule K X} (hV : D.good V)
    (f : ℕ → K) (hf : Function.Injective f) (b : K)
    (same : ∀ i, D.r (part A J V (f i)) = D.r (part A J V b)) (a : K) :
    D.r (part A J V b) ≤ D.r (part A J V a) := by
  classical
  by_contra! hn
  let δ := D.r (part A J V b) - D.r (part A J V a)
  have hp : 0 < δ := sub_pos.mpr hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (D.u (LinearMap.range J) / δ)
  have h := (bound D hV ((Finset.range n).image f) a).trans
    (D.mono_u LinearMap.map_le_range)
  rw [Finset.sum_image hf.injOn] at h
  simp only [same, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact not_lt_of_ge h ((div_lt_iff₀ hp).mp hn')

/-- Rank of an output from the solution space, with V the kernel of
the fixed output projection. -/
def readout (V : Submodule K X) (a : K) : ℝ :=
  D.r (part A J ⊤ a) - D.r (part A J V a)

/-- Total absolute error over arbitrary distinct specializations is at most
the image rank of the variable coefficient, even with existential witnesses. -/
theorem sharp {V : Submodule K X} (hV : D.good V) (s : Finset K) (b : K)
    (outer : ∀ a, D.r (part A J ⊤ b) ≤ D.r (part A J ⊤ a))
    (inner : ∀ a, D.r (part A J V b) ≤ D.r (part A J V a)) :
    (∑ a ∈ s, |readout D V a - readout D V b|) ≤ D.u (LinearMap.range J) := by
  classical
  let p := fun a => readout D V a ≤ readout D V b
  have hst : Disjoint (s.filter p) (s.filter (fun a => ¬p a)) := by
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  refine le_trans ?_ (mixed D hV _ _ hst b b)
  apply add_le_add
  · refine Finset.sum_le_sum ?_
    intro a ha
    have h : readout D V a ≤ readout D V b := (Finset.mem_filter.mp ha).2
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    unfold readout
    linarith only [outer a]
  · refine Finset.sum_le_sum ?_
    intro a ha
    have h : readout D V b < readout D V a := lt_of_not_ge (Finset.mem_filter.mp ha).2
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    unfold readout
    linarith only [inner a]

variable {Z : Type*} [AddCommGroup Z] [Module K Z]

/-- A genuine image-rank readout of a projected kernel.
The domain X incorporates the fixed input relations. -/
theorem readout_rank (B : X →ₗ[K] Z) (w : Submodule K Z → ℝ)
    (rankNull : ∀ {S}, D.good S →
       D.r S = D.r (S ⊓ LinearMap.ker B) + w (S.map B)) (a : K) :
    w ((LinearMap.ker (pencil A J a)).map B) = readout D (LinearMap.ker B) a := by
  have h := rankNull (D.ker D.top a)
  simp only [readout, part, top_inf_eq] at h ⊢
  rw [inf_comm (LinearMap.ker B)]
  linarith only [h]

/-- Specialize at a scalar b with an infinite orbit f. The two relevant
kernel dimensions are unchanged along this orbit. Each occurrence of the
variable graph adds at most one unary coordinate to the image of J. -/
theorem orbit_variation (B : X →ₗ[K] Z) (w : Submodule K Z → ℝ)
    (rankNull : ∀ {S}, D.good S →
       D.r S = D.r (S ⊓ LinearMap.ker B) + w (S.map B))
    (hB : D.good (LinearMap.ker B))
    (f : ℕ → K) (hf : Function.Injective f) (b : K)
    (outer : ∀ i, D.r (part A J ⊤ (f i)) = D.r (part A J ⊤ b))
    (inner : ∀ i, D.r (part A J (LinearMap.ker B) (f i)) =
      D.r (part A J (LinearMap.ker B) b))
    (s : Finset K) :
    (∑ a ∈ s, |w ((LinearMap.ker (pencil A J a)).map B) -
        w ((LinearMap.ker (pencil A J b)).map B)|) ≤ D.u (LinearMap.range J) := by
  simp only [readout_rank D B w rankNull]
  exact sharp D hB s b (minimum_orbit D D.top f hf b outer)
    (minimum_orbit D hB f hf b inner)

/-- Convert the budget into the reported mean-rank error. -/
theorem mean_error {α : Type*} (r : α → ℝ) (s : Finset α) (hs : s.Nonempty) (z h : ℝ)
    (budget : (∑ a ∈ s, |r a - z|) ≤ h) :
    |(∑ a ∈ s, r a) / s.card - z| ≤ h / s.card := by
  have hp : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hu := (Finset.abs_sum_le_sum_abs (fun a => r a - z) s).trans budget
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hu
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right hu hp.le

#print axioms charge
#print axioms mixed
#print axioms sharp
#print axioms minimum_orbit
#print axioms orbit_variation
#print axioms mean_error

end Graviterra.ScalarPencil
end
