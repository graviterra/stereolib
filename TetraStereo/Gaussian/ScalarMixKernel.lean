import TetraStereo.Gaussian.ScalarMixMasks
import TetraStereo.Gaussian.ScalarColumnScores

/-!
# Graviterra — a rank identity for experiments on groups of copies

Two operators agreeing on a group of copies and commuting with its
mask have solution sets with the same projection to that group.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {J K : Type} [Fintype J] [Fintype K]
  {P : Set (J → V I u hu)} {X Y Z A : V I u hu →+ V I u hu}
  (i o : K → J)

def StableCopies (P : Set (J → V I u hu)) :=
  ∀ e : Selector I, ∀ v ∈ P, frame u hu e ∘ v ∈ P

def Uniform (X : V I u hu →+ V I u hu) :=
  ∀ e : Selector I, ∀ v, X (frame u hu e v) = frame u hu e (X v)

omit [Fintype J] [Fintype K] [DecidableEq I] in
theorem move_kernel (h : ∀ v ∈ P, A ∘ v ∈ P) (eq : ∀ x, Y (A x) = A (X x))
    {v : J → V I u hu} (hv : v ∈ part (residual i o X) P) :
    A ∘ v ∈ part (residual i o Y) P := by
  refine ⟨h _ hv.1,(res_zero _ _ _ _).mpr ?_⟩
  exact fun k => (congrArg A ((res_zero _ _ _ _).mp hv.2 k)).trans (eq _).symm

omit [Fintype J] [Fintype K] [DecidableEq I] in
theorem uniform_kernel (h : StableCopies P) (eq : Uniform X) :
    StableCopies (part (residual i o X) P) :=
  fun e _ hv => move_kernel i o (h e) (eq e) hv

omit [Fintype J] [Fintype K] in
theorem kernel_mask (s : Finset I) (h : StableCopies P)
    (eq : ∀ x, Y (mask u hu s x) = mask u hu s (X x)) :
    piece (part (residual i o X) P) s ⊆ piece (part (residual i o Y) P) s := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨_,move_kernel i o (A := mask u hu s) (h _) eq hv,funext fun _ => mask_twice _ _ _ _⟩

structure SplitsAt (s : Finset I) (X Y : V I u hu →+ V I u hu) : Prop where
  fwd : ∀ x, Y (mask u hu s x) = mask u hu s (X x)
  rev : ∀ x, X (mask u hu s x) = mask u hu s (Y x)
  unif : Uniform Y

omit [Fintype J] [Fintype K] in
theorem coincide {s : Finset I} (h : StableCopies P) (e : SplitsAt s X Y) :
    piece (part (residual i o X) P) s = piece (part (residual i o Y) P) s :=
  Subset.antisymm (kernel_mask i o s h e.fwd) (kernel_mask i o s h e.rev)

omit [Fintype J] [Fintype K] in
theorem SplitsAt.stable {s : Finset I} (e : SplitsAt s X Y) (h : StableCopies P) :
    ∀ v ∈ part (residual i o X) P, mask u hu s ∘ v ∈ part (residual i o X) P := by
  intro v hv
  refine move_kernel i o (A := mask u hu s) (h _) ?_ hv
  intro x
  exact (e.rev _).trans (((e.unif _ _).symm).trans (e.fwd _))

variable (hp : (ambient (model I u hu)).alg.has P) (stable : StableCopies P)
  (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
  (hy : (ambient (model I u hu)).alg.has (ScalarTerms.graph Y))
  (hz : (ambient (model I u hu)).alg.has (ScalarTerms.graph Z))
  {s : Finset I} (left : SplitsAt s X Y) (right : SplitsAt sᶜ X Z)

include hp stable hx hy hz left right

theorem rank_mix :
    rank (part (residual i o X) P) =
      fraction s * rank (part (residual i o Y) P) +
      (1-fraction s) * rank (part (residual i o Z) P) := by
  rw [masked_sum s (part_has (graph_residual i o hx) hp) (right.stable i o stable),
    coincide i o stable left,coincide i o stable right,
    masked_rank s (part_has (graph_residual i o hy) hp) (uniform_kernel i o stable left.unif),
    masked_rank sᶜ (part_has (graph_residual i o hz) hp) (uniform_kernel i o stable right.unif),
    fraction_compl]

#print axioms move_kernel
#print axioms kernel_mask
#print axioms coincide
#print axioms rank_mix

end Graviterra.Gaussian.Cycle
end
