import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackScales

/-! # All finite frames of weighted Pauli outcomes retain the comparison gap -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch Feedback
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {r : Bool}
  {y : Sites I → Z} {L : (Sites I → Z) → Sites I → Z → Bra}

theorem pauli_separated {Z : Type*} {r : Bool} {F : Site → Z → Bra}
    (p : ∀ i z, PauliRay r (F i z)) : Separated r (law F false) (law F true) := by
  intro y
  choose C e w using fun i => p i (y i)
  choose a q s using w
  choose t t0 u using s
  obtain ⟨G,g,d⟩ := representative r (C := C) (fun h i => e i h)
  choose z v using fun i => matched (q i) (g.frame i) (g.pin i)
  have h (i) : ket (F i (y i)) = t i • ket (G i (z i)) := by rw [u,v]
  rw [law_scaled h,law_scaled h,mul_left_comm (3/5:ℝ),mul_left_comm (peak r)]
  have m : 0 ≤ ∏ i, t i := prod_nonneg fun i _ => t0 i
  exact (d z).imp (fun x => mul_le_mul_of_nonneg_left x m) (fun x => mul_le_mul_of_nonneg_left x m)

omit [Fintype I] [Fintype J] in
theorem Layout.pauli_gapped (f : PauliRows r F) : l.Gapped r (gauge F) :=
  ⟨gauge_frame f.1,fun i => pauli_separated (fun t => f.2 (l.sites (.inl (i,t))))⟩

theorem Layout.pauli_compress (p : Route.Policy k (PauliRows r) L) :
    Garble (pathTable L (l.branch false)) (pathTable L (l.branch true))
      (fun c : Fin n → Bool => Hidden.trials r false c) (fun c => Hidden.trials r true c) := by
  have h := p.map id id (fun _ => rfl) gauge (fun _ => l.pauli_gapped) gauge_local
  simpa only [gauge_gauge,Function.id_comp] using l.policy_compress h

theorem Layout.pauli_all (p : Route.Policy k (PauliRows r) L) :
    variation (pathTable L (l.cat false)) (pathTable L (l.cat true)) ≤
      Hidden.rate (paletteMode r)^n ∧
    rootLoss (pathTable L (l.cat false)) (pathTable L (l.cat true)) ≤ 2 * branchMass r n :=
  ⟨l.compressed_variation (l.pauli_compress p),l.compressed_loss (l.pauli_compress p)⟩

assert_kernel_only pauli_separated
assert_kernel_only Layout.pauli_gapped
assert_kernel_only Layout.pauli_compress
assert_kernel_only Layout.pauli_all

end
end TetraStereo.Clar.Hidden
