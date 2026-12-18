import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredFull

/-! # A single batch realizes the static upper experiment in the stored-copy model -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch Stored
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : Bool}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

theorem full_pool {F : Sites I → Bool → Bra} (h : PauliRows r F)
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    {D : (Fin k → Bits I) → ℝ} (d : ∀ z, 0 ≤ D z ∧ D z ≤ 1) :
    Pool (Fin k) Bool r v w
      ⟨readSeries (table F v) D,allTouches I k⟩
      ⟨readSeries (table F w) D,allTouches I k⟩ := by
  rw [←batch_bill D (table_dist h.1 hv),←batch_bill D (table_dist h.1 hw)]
  let G (j : Fin k × Sites I) := F j.2
  have a : parallel (Fin k) (PauliRows r) G := fun _ => h
  refine ⟨false,G,1,a,.step (k := 0) (B := fun _ => true) (G := G)
    (fun _ _ => rfl) a (fun _ _ => rfl) ?_⟩
  exact fun z _ => .stop (D (lane z)) (d _).1 (d _).2

theorem Enough.pool {W : Bits I → Product.Row (Sites I)} (p : Permit E (paletteMode r) W)
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    (h : Enough W v w k) :
    ∃ x y, Pool (Fin k) Bool r v w x y ∧ 2/3 ≤ success x y := by
  obtain ⟨x,y,e,_,_,s⟩ := h
  obtain ⟨D,d,a,b⟩ := e.rule
  obtain ⟨F,f,rfl⟩ := p.pauli
  rw [seen_row] at a b
  refine ⟨_,_,full_pool f hv hw d,?_⟩
  simpa only [success,a,b] using s

assert_kernel_only full_pool
assert_kernel_only Enough.pool

end
end TetraStereo.Clar.Hidden
