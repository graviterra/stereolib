import TetraStereo.Combinatorics.UniversalContactLift
import TetraStereo.Combinatorics.UniversalContactRange

/-!
# A single interpolated edge controls all the unlisted distances

This proof uses an unsigned circle identity along a continuous path.
No coordinatewise interpolation of the missing distances is assumed.
Any independent interval constraints on them, including strict or
one-sided exclusions, hold throughout the lifted motion.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan
open Set HexagonStrip
open scoped unitInterval
noncomputable section

variable {J : Type} {l L : ℝ} {k : J → ℝ}
  {p q : (Fin 3 ⊕ J) → V} {R : Set ((Fin 3 ⊕ J) → V)}

def IntervalScreen (R : Set ((Fin 3 ⊕ J) → V)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, ∀ z, (∀ i j, sepSq z i j ∈ uIcc (sepSq p i j) (sepSq q i j)) → z ∈ R

set_option maxHeartbeats 900000 in
theorem no_overshoot [Finite J] [Nonempty J] (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (a : Model l L k p) (b : Model l L k q) (same : Compatible p q) :
    ∃ γ : Path p q, ∀ t, Model l L k (γ t) ∧
      ∀ i j, sepSq (γ t) i j ∈ uIcc (sepSq p i j) (sepSq q i j) := by
  obtain ⟨s,hs,A⟩ := a
  obtain ⟨u,hu,B⟩ := b
  obtain ⟨γ,hγ⟩ := common_lift (hl.trans_le hs.1) (hl.trans_le hu.1) hk A B same
  have pos (t : I) := hl.trans_le (common_band hs hu t).1
  refine ⟨γ,fun t => ⟨⟨_,common_band hs hu t,hγ t⟩,?_⟩⟩
  intro i j
  let d := fun t : I => sepSq (γ t) i j
  have cont : Continuous d :=
    (((continuous_apply (Sum.inr (α := Fin 3) i)).comp γ.continuous).sub
      ((continuous_apply (Sum.inr (α := Fin 3) j)).comp γ.continuous)).norm.pow 2
  have cap (v : I) : (1-(v:ℝ))*s+(v:ℝ)*u < 4 :=
    ((hγ v i).le (pos v) (hk i)).trans_lt (sub_lt_self _ (hk i))
  have h := distance_range (hk i) (hk j) cont (fun _ => sq_nonneg _) cap
    (fun v => pair_circle (hγ v i) (hγ v j) (pos v) (cap v)) t
  simpa only [d,γ.source,γ.target] using h

def System (l L : ℝ) (k : J → ℝ) (R : Set ((Fin 3 ⊕ J) → V)) :=
  {z | Model l L k z ∧ z ∈ R}

theorem Compatible.join [Finite J] [Nonempty J] (same : Compatible p q)
    (hl : 0 < l) (hk : ∀ i, 0 < k i) (screen : IntervalScreen R)
    (hp : p ∈ System l L k R) (hq : q ∈ System l L k R) :
    JoinedIn (System l L k R) p q := by
  obtain ⟨γ,hγ⟩ := no_overshoot hl hk hp.1 hq.1 same
  exact ⟨γ,fun t => ⟨(hγ t).1,screen p hp.2 q hq.2 _ (hγ t).2⟩⟩

def Contacts {E : Type} (es : List E) (i j : E → J) (lo hi : E → ℝ) :
    Set ((Fin 3 ⊕ J) → V) :=
  {p | ∀ e ∈ es, sepSq p (i e) (j e) ∈ Icc (lo e) (hi e)}

theorem contacts_screen {E : Type} (es : List E) (i j : E → J) (lo hi : E → ℝ) :
    IntervalScreen (Contacts es i j lo hi) := by
  intro x hx y hy z h e he
  have a := hx e he
  have b := hy e he
  rcases mem_uIcc.mp (h (i e) (j e)) with r|r
  · exact ⟨a.1.trans r.1,r.2.trans b.2⟩
  exact ⟨b.1.trans r.1,r.2.trans a.2⟩

assert_kernel_only no_overshoot
assert_kernel_only Compatible.join
assert_kernel_only contacts_screen
end
end TetraStereo.Combinatorics.Universal.Flip.Fan
