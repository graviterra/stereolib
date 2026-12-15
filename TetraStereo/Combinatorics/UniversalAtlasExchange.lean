import TetraStereo.Combinatorics.UniversalAtlasExchangeMatrix

/-!
# Orientation transport through nondegenerate tetrahedra

At most four label substitutions, followed by a possible reordering,
suffice. Each new target label can enter without losing an earlier
target label. Indeed, the reverse exchange has nonzero volume and so
cannot repeat one of its remaining labels. No other point of the
ambient placement is needed, and arbitrary degeneracies outside the
two starting frames are harmless.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip

variable {I : Type}

inductive Exchanges (p : I → V) (q : Quad I) : ℕ → Quad I → Prop
  | start (h : volume p q ≠ 0) : Exchanges p q 0 q
  | shift {n t} (before : Exchanges p q n t) (i : Fin 4) (x : I)
      (live : volume p (Function.update t i x) ≠ 0) :
      Exchanges p q (n+1) (Function.update t i x)

theorem Exchanges.live {p : I → V} {q t : Quad I} {n : ℕ} (h : Exchanges p q n t) :
    volume p t ≠ 0 := by
  cases h <;> assumption

theorem labels_update (t : Quad I) (i : Fin 4) (x : I) :
    labels (Function.update t i x) ⊆ x :: labels t := by
  intro a ha
  obtain ⟨j,rfl⟩ := mem_labels.mp ha
  by_cases e : j = i
  · rw [e,Function.update_self]
    exact List.mem_cons_self
  rw [Function.update_of_ne e]
  exact List.mem_cons_of_mem _ (slot_mem t j)

/-- Install any selected slots of r by taking labels only from the
two frames. Repetitions in the request are permitted. -/
theorem fill (p : I → V) (q r : Quad I) (hq : volume p q ≠ 0) (hr : volume p r ≠ 0)
    (ks : List (Fin 4)) :
    ∃ t, Exchanges p q ks.length t ∧ ks.map r ⊆ labels t ∧ labels t ⊆ ks.map r ++ labels q := by
  induction ks with
  | nil => exact ⟨q,.start hq,by simp,fun _ h => h⟩
  | cons k ks ih =>
    obtain ⟨t,h,inside,sub⟩ := ih
    obtain ⟨i,new,rev⟩ := exchange_slot p h.live hr k
    have ins : r k ∈ labels (Function.update t i (r k)) :=
      mem_labels.mpr ⟨i,Function.update_self _ _ _⟩
    refine ⟨_,.shift h i (r k) new,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with eq|hit
      · exact eq.symm ▸ ins
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hit
      obtain ⟨j,e⟩ := mem_labels.mp (inside hit)
      by_cases ji : j = i
      · subst j
        by_cases uk : u = k
        · exact uk.symm ▸ ins
        have bad : Function.update r k (t i) u = Function.update r k (t i) k := by
          rw [Function.update_of_ne uk,Function.update_self,e]
        exact (uk (volume_injective p rev bad)).elim
      exact mem_labels.mpr ⟨j,(Function.update_of_ne ji _ _).trans e⟩
    intro x hx
    rcases List.mem_cons.mp (labels_update t i (r k) hx) with eq|hit
    · exact List.mem_cons.mpr (.inl eq)
    exact List.mem_cons_of_mem _ (sub hit)

theorem exchange (p : I → V) (P : Quad I → Prop)
    (step : ∀ q r, volume p q ≠ 0 → volume p r ≠ 0 →
      (∃ ys : List I, ys.length ≤ 5 ∧ labels q ⊆ ys ∧ labels r ⊆ ys) → (P q ↔ P r))
    (q r : Quad I) (hq : volume p q ≠ 0) (hr : volume p r ≠ 0) : P q ↔ P r := by
  have travel {n t} (path : Exchanges p q n t) : P q ↔ P t := by
    induction path with
    | start => rfl
    | @shift n u prev i x live ih =>
      exact ih.trans (step u _ prev.live live ⟨x :: labels u,by simp [labels_length],
        fun _ a => List.mem_cons_of_mem x a,labels_update u i x⟩)
  obtain ⟨t,path,sub,_⟩ := fill p q r hq hr (List.finRange 4)
  exact (travel path).trans (step t r path.live hr ⟨labels t,by simp [labels_length],
    fun _ h => h,sub⟩)

assert_kernel_only fill
assert_kernel_only exchange

end TetraStereo.Combinatorics.UniversalStereo.Atlas
