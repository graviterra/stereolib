import TetraStereo.Gaussian.ScalarFrameTranspose

/-!
# Graviterra — transposed copies preserve ranks per copy

The transposed predicate consists of independent copies of the original
predicate, with the component index exchanged with the external index.
At every finite stage this is an explicit bijection onto a power.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Filter Hat Shear ScalarTerms ScalarTable Cycle
variable {I J : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}

def amp (P : Set (J → V I u hu)) : Set (J × I → V I u hu) :=
  {z | ∀ i, row i z ∈ P}

def stageCopy (P : Label (model I u hu) J) : Label (model I u hu) (J × I) :=
  fun n => {
    carrier := {x | ∀ i : I, (fun j d => x (j,d) i) ∈ P n}
    zero_mem' := fun _ => (P n).zero_mem
    add_mem' := fun h k i => (P n).add_mem (h i) (k i)
    neg_mem' := fun h i => (P n).neg_mem (h i) }

def stageEquiv (P : Label (model I u hu) J) (n : ℕ) :
    stageCopy P n ≃ (I → P n) where
  toFun x i := ⟨fun j d => x.val (j,d) i, x.property i⟩
  invFun x := ⟨fun p i => (x i).val p.1 p.2,fun i => (x i).property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def extract (i : I) (f : Bundle (model I u hu) (J × I)) :
    Bundle (model I u hu) J := fun n w j d => f n w (j,d) i

theorem evaluate (i : I) (f : Bundle (model I u hu) (J × I)) :
    row i (vector _ _ f) = vector _ _ (extract i f) := by
  classical
  funext j
  apply ext_broadcast u hu
  intro d
  rw [inspect]
  rfl

theorem hat_copy (P : Label (model I u hu) J) : hat (stageCopy P) = amp (hat P) := by
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩ i
    exact ⟨extract i f,fun n w => hf n w i,(evaluate i f).symm⟩
  intro h
  choose f hf e using (show ∀ i, ∃ f, (∀ n w, f n w ∈ P n) ∧ vector _ _ f = row i v from h)
  let g : Bundle (model I u hu) (J × I) := fun n w p i => f i n w p.1 p.2
  exact ⟨g,fun n w i => hf i n w,by_row fun i => (evaluate i g).trans (e i)⟩

variable [Fintype J] {P Q : Set (J → V I u hu)}

omit [Fintype J] in
theorem arithmetic (h : (ambient (model I u hu)).alg.has P) :
    (ambient (model I u hu)).alg.has (amp P) := by
  obtain ⟨R,rfl⟩ := h
  exact ⟨_,hat_copy R⟩

theorem scale (hp : (ambient (model I u hu)).alg.has P) :
    rank (amp P) = Fintype.card I * rank P := by
  obtain ⟨R,rfl⟩ := hp
  rw [← hat_copy,rank_hat,rank_hat]
  apply tendsto_nhds_unique (dim_tendsto _)
  apply ((dim_tendsto R).const_mul (Fintype.card I : ℝ)).congr
  intro n
  have e := (size_congr ((model I u hu).V n) (stageEquiv R n)).trans
    (size_pi _ (fun _ : I => ↥(R n)))
  simpa only [stage,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using e.symm

omit [Fintype J] in
theorem amp_cap (P Q : Set (J → V I u hu)) : amp (P ∩ Q) = amp P ∩ amp Q := by
  ext v
  exact forall_and

theorem dist_scale (h : (ambient (model I u hu)).alg.has P)
    (g : (ambient (model I u hu)).alg.has Q) :
    ScalarTable.dist (ranked (model I u hu)) (amp P) (amp Q) =
      Fintype.card I * ScalarTable.dist (ranked (model I u hu)) P Q := by
  change rank (amp P) + rank (amp Q) - 2 * rank (amp P ∩ amp Q) =
    Fintype.card I * (rank P + rank Q - 2 * rank (P ∩ Q))
  rw [← amp_cap,scale h,scale g,scale ((ambient _).alg.cap h g)]
  ring

#print axioms evaluate
#print axioms hat_copy
#print axioms scale
#print axioms dist_scale

end Graviterra.Gaussian.Fold
end
