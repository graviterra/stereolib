import TetraStereo.Gaussian.ScalarRegularAction
import TetraStereo.Gaussian.ScalarRetag
import TetraStereo.Gaussian.HatOperatorRank

/-!
# Graviterra — an arithmetic change of adapted frames

A componentwise change of basis on the eight exterior coordinates
is applied independently in every slot. It lifts to the original
function quotient and transports all weighted tests in all arities.
-/

noncomputable section
namespace Graviterra.Gaussian.Align

open Function Set Hat Shear ScalarTerms ScalarTable
variable {N m : ℕ}

def combine (F G : Frame N) : Frame N where
  basis := F.basis * G.basis
  dual := G.dual * F.dual
  right := by rw [mul_assoc,← mul_assoc G.basis,G.right,one_mul,F.right]
  left := by rw [mul_assoc,← mul_assoc F.dual,F.left,one_mul,G.left]

def inverse (F : Frame N) : Frame N := ⟨F.dual,F.basis,F.left,F.right⟩

def toWords (N m : ℕ) := AddEquiv.ofBijective (Shear.read N m) (read_bijective N m)

def shift (F : Frame N) (m : ℕ) : AddMonoid.End (Stage N m) :=
  (toWords N m).symm.toAddMonoidHom.comp ((run m F.basis).comp (Shear.read N m))

theorem words (F : Frame N) (x : Stage N m) :
    Shear.read N m (shift F m x) = run m F.basis (Shear.read N m x) :=
  (toWords N m).apply_symm_apply _

theorem undo (F : Frame N) (x : Stage N m) :
    shift (inverse F) m (shift F m x) = x := by
  apply Shear.read_injective
  rw [words,words,run_mul,show (inverse F).basis * F.basis = 1 from F.left,run_one]

theorem coords (F G : Frame N) (x : Stage N m) :
    (combine F G).coords m (shift F m x) = G.coords m x := by
  change run m (G.dual * F.dual) (Shear.read N m (shift F m x)) = _
  rw [words,run_mul,mul_assoc,F.left,mul_one]
  rfl

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) (F : Frames I)

def atDepth : Operators (model I u hu) := fun n => {
  toFun x i := shift (F n i) (slots n) (x i)
  map_zero' := funext fun i => (shift (F n i) (slots n)).map_zero
  map_add' _ _ := funext fun i => (shift (F n i) (slots n)).map_add _ _ }

def rev (F : Frames I) : Frames I := fun n i => inverse (F n i)

def change (F : Frames I) : V I u hu ≃+ V I u hu where
  toFun := liftEnd (model I u hu) (atDepth u hu F)
  invFun := liftEnd (model I u hu) (atDepth u hu (rev F))
  map_add' := (liftEnd (model I u hu) (atDepth u hu F)).map_add
  left_inv x := by
    obtain ⟨f,rfl⟩ := onto _ x
    rw [liftEnd_apply,liftEnd_apply]
    exact congrArg _ (funext fun n => funext fun w => funext fun i => undo (F n i) (f n w i))
  right_inv x := by
    obtain ⟨f,rfl⟩ := onto _ x
    rw [liftEnd_apply,liftEnd_apply]
    exact congrArg _ (funext fun n => funext fun w => funext fun i =>
      undo (inverse (F n i)) (f n w i))

theorem graph_change : (ambient (model I u hu)).alg.has (ScalarTerms.graph (change u hu F)) :=
  has_graph _ (atDepth u hu F)

theorem graph_back :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (change u hu F).symm) :=
  has_graph _ (atDepth u hu (rev F))

def rotated (F G : Frames I) : Frames I := fun n i => combine (F n i) (G n i)

theorem transport (G : Frames I) (p : Tests I) (J : Type) [Fintype J] :
    Retag.pull (change u hu F) (hat (testLabel (rotated F G) p J u hu)) =
      hat (testLabel G p J u hu) := by
  let T := atDepth u hu F
  change (fun v => liftEnd (model I u hu) T ∘ v) ⁻¹' _ = _
  rw [← hat_pull _ (each_ok (model I u hu) T J)]
  apply congrArg hat
  funext n
  apply AddSubgroup.ext
  intro x
  refine forall_congr' fun j => forall_congr' fun i => ?_
  change (∀ w : Word (slots n), (p n i).score.value w < (p n i).threshold (depth n) →
    (combine (F n i) (G n i)).coords (slots n) (shift (F n i) (slots n) (x j i)) w = 0) ↔ _
  rw [coords]
  rfl

theorem aligns (G B : Frames I) (p : Tests I) (J : Type) [Fintype J]
    (h : ∀ n i, (B n i).parity = (rotated F G n i).parity) :
    Retag.pull (change u hu F) (hat (testLabel B p J u hu)) =
      hat (testLabel G p J u hu) := by
  rw [test_eq_of_parity B (rotated F G) p J u hu (Filter.Eventually.of_forall h)]
  exact transport u hu F G p J

#print axioms words
#print axioms undo
#print axioms coords
#print axioms graph_change
#print axioms graph_back
#print axioms transport
#print axioms aligns

end Graviterra.Gaussian.Align
end
