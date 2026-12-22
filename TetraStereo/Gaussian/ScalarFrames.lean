import TetraStereo.Gaussian.ScalarGenerated
import TetraStereo.Gaussian.ScalarGaussian
import TetraStereo.Gaussian.ShearHatCuts

/-!
# Graviterra — countably generated cuts and the frame maps

Use any countable family of cuts, allowing arbitrary depth dependence.
Adjoin every partial coordinate selection on the frame set, including
zero padding, repetition and all permutations. The resulting diagram
still admits the exchange.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable ScalarSyntax ScalarGenerated

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev Selector (I : Type) := I → Option I

def frameStage (e : Selector I) : Operators (model I u hu) :=
  fun _ => {
    toFun := fun v i => (e i).elim 0 v
    map_zero' := by funext i; cases e i <;> rfl
    map_add' := by intro v w; funext i
                   change (e i).elim 0 (v + w) = (e i).elim 0 v + (e i).elim 0 w
                   cases e i
                   · exact (add_zero _).symm
                   rfl }

def frame (e : Selector I) := liftEnd (model I u hu) (frameStage u hu e)

theorem frame_commute (e : Selector I) (T : (n : ℕ) → AddMonoid.End (Core n)) :
    ∀ x, frame u hu e (liftEnd (model I u hu) (fun n => repeatFrame I (T n)) x) =
      liftEnd (model I u hu) (fun n => repeatFrame I (T n)) (frame u hu e x) := by
  let A : Operators (model I u hu) := fun n => repeatFrame I (T n)
  have f : frameStage u hu e * A = A * frameStage u hu e := by
    funext n
    apply AddMonoidHom.ext
    intro x
    funext i
    change (e i).elim 0 (fun j => T n (x j)) = T n ((e i).elim 0 x)
    cases e i <;> simp
  intro x
  obtain ⟨v,rfl⟩ := onto (model I u hu) x
  unfold frame
  simp only [liftEnd_apply]
  apply congrArg
  funext n w
  exact DFunLike.congr_fun (congrFun f n) (v n w)

variable {A : Type} [Countable A] (cuts : A → Cuts I)

def sensors : ListOf (V I u hu) where
  index := A ⊕ Selector I
  small := by classical exact inferInstanceAs (Countable (A ⊕ (I → Option I)))
  sort := Sum.elim (fun _ => Unit) (fun _ => Bool)
  fin := by
    rintro (a|e)
    · exact inferInstanceAs (Fintype Unit)
    exact inferInstanceAs (Fintype Bool)
  pred := by
    rintro (a|e)
    · exact hat (frameCut (cuts a) Unit u hu)
    exact ScalarTerms.graph (frame u hu e)

variable [Module ℚ (V I u hu)]

def data : Source (ambient (model I u hu)) (sensors u hu cuts) where
  ranks := Hat.ranks _
  linear := Hat.linear _
  entries := by
    rintro (a|e)
    · exact ⟨frameCut (cuts a) Unit u hu,rfl⟩
    exact has_graph _ (frameStage u hu e)

def diagram := complete (data u hu cuts)

theorem has_cut (a : A) : (diagram u hu cuts).has (hat (frameCut (cuts a) Unit u hu)) :=
  entry (data u hu cuts) (.inl a)

theorem has_frame (e : Selector I) : (diagram u hu cuts).has (ScalarTerms.graph (frame u hu e)) :=
  entry (data u hu cuts) (.inr e)

theorem keep_repeat (T : (n : ℕ) → AddMonoid.End (Core n))
    (h : ∀ a, tupleMap Unit (liftEnd (model I u hu) (fun n => repeatFrame I (T n))) ''
      hat (frameCut (cuts a) Unit u hu) = hat (frameCut (cuts a) Unit u hu)) :
    Preserves (diagram u hu cuts)
      (liftEnd (model I u hu) (fun n => repeatFrame I (T n))) := by
  apply keeps (data u hu cuts) (has_graph _ _)
  rintro (a|e) v hv
  · exact (h a).subset ⟨v,hv,rfl⟩
  exact (frame_commute u hu e T (v false)).trans (congrArg _ hv)

theorem keep_shear : Preserves (diagram u hu cuts) (shear I u hu) :=
  keep_repeat u hu cuts (fun n => U (depth n) (slots n))
    (fun a => fixed_frame_shear (cuts a) Unit u hu)

theorem keep_cuber : Preserves (diagram u hu cuts) (cuber I u hu) :=
  keep_repeat u hu cuts (fun n => L (depth n) (slots n))
    (fun a => fixed_frame_cuber (cuts a) Unit u hu)

theorem countable_exchange :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad,
      Conjugate ℚ (diagram u hu cuts) (shear I u hu) (action I u hu c) ∧
      Swap ℚ (diagram u hu cuts) (shear I u hu) (action I u hu c) :=
  exchange I u hu _ (incl _) (dense _) (ScalarGenerated.lin _)
    (keep_shear u hu cuts) (keep_cuber u hu cuts)

#print axioms frame_commute
#print axioms has_cut
#print axioms has_frame
#print axioms countable_exchange

end Graviterra.Gaussian
end
