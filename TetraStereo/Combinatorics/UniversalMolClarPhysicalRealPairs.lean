import TetraStereo.Combinatorics.UniversalMolClarPhysicalAdaptive

/-! # Optimality of X/X against conditional real joint POVMs

The two measurements use exactly the ordinary X signs. Equality
of computational probabilities and support at zero magnetization
are the only assumptions on the two ensembles. For real density
matrices the same bound holds for arbitrary complex joint POVMs.
-/
namespace TetraStereo.Clar.Physical.Probe
open Finset Quantum Product Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {i j : Sites I}
  {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}
  {T : Type*} [Fintype T] {M : Labels i j → T → PairOp}

theorem equator_product (h : i ≠ j) (z : Bits I) (u : ℂ) (t : Two) :
    slice i j z (equator u t) =
      effect (pairBra i j z (rotated u t.1) (bra true t.2)) := by
  funext x y
  rw [slice,effect,pair_entry h,pair_entry h]
  by_cases p : fixed i j z x <;> by_cases q : fixed i j z y <;>
    simp [p,q,equator,projector,localBits]
  ring

def direct (i j : Sites I) : Labels i j → Two → PairOp := fun _ => equator 1

theorem ordinary (h : i ≠ j) (o : Labels i j × Two) :
    outcome (direct i j) o = effect (setting (xmask i j) (assemble h o)) := by
  have e : localBits i j (assemble h o) = o.2 := local_embed h o.1.val o.2
  have p : (assemble h o) i = o.2.1 := congrArg Prod.fst e
  have q : (assemble h o) j = o.2.2 := congrArg Prod.snd e
  rw [outcome,direct,equator_product h,pair_setting,p,q]
  apply congrArg effect
  funext k
  by_cases x : k = i
  · subst k
    simp [pairBra,show rotated 1 = bra true by funext a b; simp [rotated,phase]]
  by_cases y : k = j
  · simp [pairBra,y,h.symm]
  have a : fixed i j o.1.val (assemble h o) := fixed_put _ _ _ _ _
  simp [pairBra,x,y,a k x y]

theorem direct_total (h : i ≠ j) (A : Ens (Bits I) r) (B : Ens (Bits I) s) :
    total A B (direct i j) = variation A B (xmask i j) := by
  rw [variation,←Equiv.sum_comp (assemble h)]
  simp only [total,ordinary h,contrast,gap]

theorem direct_distance (h : i ≠ j) (z : Bits I) (a : Supported A) (b : Supported B)
    (e : SameZ A B) :
    distance A B i j z (equator 1) = ‖shift A B i j z + conj (shift A B i j z)‖ / 2 := by
  simpa only [mul_one] using
    equator_distance h z a b e (u := 1) (by simp)

theorem best_real (h : i ≠ j) (a : Supported A) (b : Supported B)
    (e : SameZ A B) (k : ∀ z, POVM (M z)) (f : ∀ z, RealEffects (M z)) :
    total A B M ≤ variation A B (xmask i j) := by
  rw [←direct_total h,total_eq,total_eq]
  exact sum_le_sum fun z _ => (real_distance_le h z.val a b e (k z) (f z)).trans_eq
    (direct_distance h z.val a b e).symm

theorem best_for_real (h : i ≠ j) (a : Supported A) (b : Supported B)
    (e : SameZ A B) (aa : Ranks.RealDensity A) (bb : Ranks.RealDensity B)
    (k : ∀ z, POVM (M z)) :
    total A B M ≤ variation A B (xmask i j) := by
  rw [←direct_total h,total_eq,total_eq]
  refine sum_le_sum fun z _ => (distance_le h z.val a b e (k z)).trans_eq ?_
  rw [direct,direct_distance h z.val a b e,shift,map_sub,aa,bb,←two_mul,
    norm_mul,Complex.norm_ofNat]
  ring

assert_kernel_only equator_product
assert_kernel_only ordinary
assert_kernel_only direct_total
assert_kernel_only best_real
assert_kernel_only best_for_real
end
end TetraStereo.Clar.Physical.Probe
