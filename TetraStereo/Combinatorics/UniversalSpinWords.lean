import TetraStereo.Combinatorics.UniversalSpinCharacter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Short symmetry words suffice

A generating alphabet can require far fewer operators than listing the entire
group. Generator traces alone discard correlations. The required word length
is bounded by the dimension of the joint operator span. This argument adapts
the rational short-span proof in UniversalMolMirrorJointSpan to complex spaces.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinCharacter
open Module LinearMap

section Span
variable {A V : Type*} [AddCommGroup V] [Module ℂ V]

private def stage (r : List A → V) (n : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ v : List A, v.length < n ∧ r v = x}

private theorem stage_mono (r : List A → V) : Monotone (stage r) := by
  intro m n h
  apply Submodule.span_mono
  rintro _ ⟨v,lv,rfl⟩
  exact ⟨v,lv.trans_le h,rfl⟩

private theorem stationary (r : List A → V) (T : A → V →ₗ[ℂ] V)
    (step : ∀ a w, r (a :: w) = T a (r w)) (n : ℕ)
    (stop : stage r (n+1) ≤ stage r n) (w : List A) : r w ∈ stage r n := by
  induction w with
  | nil => exact stop (Submodule.subset_span ⟨[],Nat.zero_lt_succ n,rfl⟩)
  | cons a w ih =>
    have shift : stage r n ≤ (stage r (n+1)).comap (T a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,lv,rfl⟩
      exact Submodule.subset_span ⟨a :: v,Nat.succ_lt_succ lv,step a v⟩
    rw [step]
    exact stop (shift ih)

variable [FiniteDimensional ℂ V]

/-- Use the actual dimension reached, which can be smaller than the
dimension of the ambient representation. -/
private theorem reachable_span (r : List A → V) (T : A → V →ₗ[ℂ] V)
    (step : ∀ a w, r (a :: w) = T a (r w)) (w : List A) :
    r w ∈ Submodule.span ℂ {x | ∃ v : List A,
      v.length < finrank ℂ (Submodule.span ℂ (Set.range r)) ∧ r v = x} := by
  let S := Submodule.span ℂ (Set.range r)
  let d := finrank ℂ S
  change r w ∈ stage r d
  by_contra miss
  have grows (n : ℕ) (le : n ≤ d) : stage r n < stage r (n+1) := by
    refine lt_of_le_not_ge (stage_mono r (Nat.le_succ n)) (fun stop => ?_)
    exact miss (stage_mono r le (stationary r T step n stop w))
  have dim (n : ℕ) (hn : n ≤ d+1) : n ≤ finrank ℂ (stage r n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (grows n (by omega))))
  have incl : stage r (d+1) ≤ S := by
    apply Submodule.span_mono
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  exact Nat.not_succ_le_self d ((dim (d+1) le_rfl).trans (Submodule.finrank_mono incl))

end Span

variable {G A V W : Type*} [Group G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable (ρ : G →* End ℂ V) (σ : G →* End ℂ W) (a : A → G)

/-- Each letter may be a generator or an inverse. No relation hypotheses
are needed, only that every group element is a product of the given letters. -/
def Generates : Prop := ∀ g : G, ∃ w : List A, (w.map a).prod = g

def pairWord (w : List A) : End ℂ V × End ℂ W :=
  (ρ (w.map a).prod, σ (w.map a).prod)

/-- The accessible operator dimension, which can shrink with repeated copies. -/
def wordDimension := finrank ℂ (Submodule.span ℂ (Set.range (pairWord ρ σ a)))

theorem wordDimension_le :
    wordDimension ρ σ a ≤ (finrank ℂ V)^2 + (finrank ℂ W)^2 := by
  have h := Submodule.finrank_le (Submodule.span ℂ (Set.range (pairWord ρ σ a)))
  simpa only [wordDimension, Module.finrank_prod, Module.End, finrank_linearMap, sq] using h

private def prepend (x : A) : End ℂ (End ℂ V × End ℂ W) where
  toFun p := (ρ (a x) ∘ₗ p.1, σ (a x) ∘ₗ p.2)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

/-- For any group, equality of characters on all words shorter than the
joint dimension already implies equality everywhere. -/
theorem short_character (gen : Generates a)
    (h : ∀ w : List A, w.length < wordDimension ρ σ a →
      trace ℂ V (ρ (w.map a).prod) = trace ℂ W (σ (w.map a).prod)) :
    ∀ g, trace ℂ V (ρ g) = trace ℂ W (σ g) := by
  intro g
  obtain ⟨w,rfl⟩ := gen g
  let diff : End ℂ V × End ℂ W →ₗ[ℂ] ℂ :=
    (trace ℂ V).coprod (-(trace ℂ W))
  have step (x : A) (v : List A) :
      pairWord ρ σ a (x :: v) = prepend ρ σ a x (pairWord ρ σ a v) := by
    simp only [pairWord, List.map_cons, List.prod_cons, map_mul]
    rfl
  have bound : Submodule.span ℂ {p | ∃ v : List A,
      v.length < wordDimension ρ σ a ∧ pairWord ρ σ a v = p} ≤ ker diff := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    apply LinearMap.mem_ker.mpr
    simp [diff, pairWord, h v hv]
  have hw := bound (reachable_span (pairWord ρ σ a) (prepend ρ σ a) step w)
  rw [mem_ker] at hw
  simpa [diff, pairWord, ← sub_eq_add_neg, sub_eq_zero] using hw

variable [Fintype G]

/-- The finite-group test, including repeated irreducibles and arbitrary
degeneracies. The bound uses only the two dimensions. -/
theorem words_iff_equiv (gen : Generates a) :
    (∀ w : List A, w.length < (finrank ℂ V)^2 + (finrank ℂ W)^2 →
      trace ℂ V (ρ (w.map a).prod) = trace ℂ W (σ (w.map a).prod)) ↔
    ∃ e : V ≃ₗ[ℂ] W, ∀ g v, e (ρ g v) = σ g (e v) := by
  rw [← character_iff_equiv]
  exact ⟨fun h => short_character ρ σ a gen
    (fun w hw => h w (hw.trans_le (wordDimension_le ρ σ a))),
    fun h _ _ => h _⟩

assert_kernel_only wordDimension_le
assert_kernel_only short_character
assert_kernel_only words_iff_equiv
end TetraStereo.Combinatorics.SpinCharacter
