import TetraStereo.Combinatorics.UniversalFlipFanCollision
import TetraStereo.Combinatorics.UniversalFlipFanFiber
import TetraStereo.Combinatorics.UniversalFlipFanDistinct

/-!
# How to keep a fan injective throughout a path

On a given range of the base parameter, assume no repeated tip parameter
can flatten. Start injectively. A collision would force the product of
two initially opposite volumes to become nonnegative, contradicting the
absence of a zero along this path.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip Set

variable {J : Type} {l L : ℝ} {k : J → ℝ} {p q : (Fin 3 ⊕ J) → V}

theorem Model.tied_strict {s : ℝ} (hf : ∀ i, Fits s (k i) (p ∘ cell i))
    (hs : 0 < s) (hk : ∀ i, 0 < k i) (hp : Function.Injective p)
    {i j : J} (ne : i ≠ j) (eq : k i = k j) : s < 4-k i := by
  apply ((hf i).le hs (hk i)).lt_of_ne
  intro flat
  exact ne (Sum.inr.inj (hp (flat_equal (hf i) (by rw [eq]; exact hf j) flat :
    p (.inr i) = p (.inr j))))

theorem Model.tied_product (m : Model l L k p) (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (hp : Function.Injective p) {i j : J} (ne : i ≠ j) (eq : k i = k j) :
    orient (p ∘ cell i) * orient (p ∘ cell j) < 0 := by
  obtain ⟨s,hs,h⟩ := m
  exact tied_opp (h i) (by rw [eq]; exact h j) (hl.trans_le hs.1) (hk i)
    (fun e => ne (Sum.inr.inj (hp e)))

def NoTieFlat (l L : ℝ) (k : J → ℝ) : Prop :=
  ∀ z, Model l L k z → ∀ i j, i ≠ j → k i = k j → orient (z ∘ cell i) ≠ 0

theorem preserve [Nonempty J] (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (hp : Function.Injective p) (safe : NoTieFlat l L k)
    (path : JoinedIn {z | Model l L k z} p q) :
    JoinedIn {z | Model l L k z ∧ Function.Injective z} p q := by
  have start : Model l L k p := path.source_mem
  obtain ⟨γ,hγ⟩ := path
  refine ⟨γ,fun t => ⟨hγ t,?_⟩⟩
  apply ((show Model l L k (γ t) from hγ t).injective_iff hl hk).mpr
  intro i j ne eq clash
  let f := fun z : (Fin 3 ⊕ J) → V => orient (z ∘ cell i) * orient (z ∘ cell j)
  have cont (r : J) : Continuous (fun z : (Fin 3 ⊕ J) → V => orient (z ∘ cell r)) :=
    continuous_orient.comp (show Continuous (fun z : (Fin 3 ⊕ J) → V => z ∘ cell r)
      from continuous_pi fun u => continuous_apply (cell r u))
  have cf : Continuous f := (cont i).mul (cont j)
  have neg : f p < 0 := start.tied_product hl hk hp ne eq
  have pos : 0 ≤ f (γ t) := by
    have e : γ t ∘ cell i = γ t ∘ cell j := by
      funext u
      fin_cases u <;> first | rfl | exact clash
    unfold f
    rw [e]
    exact mul_self_nonneg _
  obtain ⟨_,⟨u,rfl⟩,zero⟩ := (isPreconnected_range γ.continuous).intermediate_value
    (show p ∈ range γ from ⟨0,γ.source⟩) (mem_range_self (f := γ) t)
    cf.continuousOn (show (0:ℝ) ∈ Icc (f p) (f (γ t)) from ⟨neg.le,pos⟩)
  exact (mul_ne_zero (safe _ (hγ u) i j ne eq) (safe _ (hγ u) j i ne.symm eq.symm)) zero

assert_kernel_only Model.tied_strict
assert_kernel_only Model.tied_product
assert_kernel_only preserve
end TetraStereo.Combinatorics.Universal.Flip.Fan
