import TetraStereo.Combinatorics.UniversalRingNetworkObstructionExact

/-!
# A single asymmetric path makes an exchange of the other paths visible

Two spokes are mirror images. The third sits closer to one head than
to the other. The same construction works with or without the head bond.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex.Twins
open HexagonStrip Universal.Choice.Orbit Equiv Recover Network Filter Topology Set
noncomputable section

def tripod : Site 3 → V
  | .inl false => !₂[1,0,0]
  | .inl true => !₂[-1,0,0]
  | .inr i => ![!₂[0,1,0],!₂[0,-1,0],!₂[1,0,1]] i

def reflectPair : Perm (Site 3) := swap (.inr 0) (.inr 1)

theorem tripod_injective : Function.Injective tripod := by
  rintro (a|i) (b|j) e
  all_goals
    have x := congrArg (fun v : V => v 0) e
    have y := congrArg (fun v : V => v 1) e
    have z := congrArg (fun v : V => v ⟨2,by decide⟩) e
    try cases a
    all_goals try cases b
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals first | rfl | (norm_num [tripod] at x <;> norm_num [tripod] at y <;>
      norm_num [tripod] at z)

theorem tripod_splayed : Splayed tripod := by
  intro i
  refine ⟨tripod (.inr i),!₂[1,0,0],?_⟩
  fin_cases i <;> norm_num [tripod,PiLp.inner_apply,Fin.sum_univ_succ]

theorem tripod_untied : ¬ Tied tripod := by
  intro h
  have e := h ⟨2,by decide⟩
  norm_num [table,tripod,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,
    Real.norm_eq_abs,sq_abs] at e

theorem reflectPair_ne : reflectPair ≠ 1 := by
  intro h
  have e : reflectPair (.inr 0) = .inr 1 := swap_apply_left _ _
  simp [h] at e

private theorem head_fixed (x : Bool) : reflectPair (.inl x) = .inl x := by
  simp [reflectPair,swap_apply_def]

theorem tripod_candidate (fused : Bool) : reflectPair ∈ candidates (Bond fused) tripod := by
  constructor
  · cases fused <;> unfold Bond reflectPair <;> decide
  rintro (a|i) (b|j)
  · simp [reflectPair,swap_apply_def]
  · cases a <;> fin_cases j <;> simp only [head_fixed] <;>
      norm_num [reflectPair,swap_apply_def,table,tripod,EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  · fin_cases i <;> cases b <;> simp only [head_fixed] <;>
      norm_num [reflectPair,swap_apply_def,table,tripod,EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  fin_cases i <;> fin_cases j <;>
    norm_num [reflectPair,swap_apply_def,table,tripod,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]

private theorem colour_test (fused : Bool) (colour : Site 3 → ℕ) :
    reflectPair ∈ stabilizer ⟨colour,edge fused⟩ (table tripod) ↔
      colour (.inr 0) = colour (.inr 1) := by
  constructor
  · intro h
    have e : colour (reflectPair (.inr 1)) = colour (.inr 1) := h.1.1 (.inr 1)
    rwa [reflectPair,swap_apply_right] at e
  intro c
  refine ⟨⟨?_,?_⟩,(tripod_candidate fused).2⟩
  · intro i
    change colour (reflectPair i) = colour i
    by_cases a : i = .inr 0
    · subst i; rw [reflectPair,swap_apply_left,c]
    by_cases b : i = .inr 1
    · subst i; rw [reflectPair,swap_apply_right,c]
    simp [reflectPair,swap_apply_def,a,b]
  change ∀ i j, edge fused (reflectPair i) (reflectPair j) = edge fused i j
  cases fused <;> unfold reflectPair <;> decide

/-- Choose the pair of geometries before choosing colours. One ordinary
equality test reads off the equality of two hidden spoke colours. -/
theorem tripod_comparison (fused : Bool) :
    ∃ᶠ q in 𝓝 tripod, Locked (Bond fused) tripod q ∧ Function.Injective q ∧
      table q ∈ family (Bond fused) (table tripod) ∧
      relabel reflectPair (table q) ∈ family (Bond fused) (table tripod) ∧
      table q ≠ relabel reflectPair (table q) ∧
      ∀ (colour : Site 3 → ℕ) (Y : Type) (read : Table (Site 3) → Y),
        Faithful ⟨colour,edge fused⟩ read →
        (read (table q) = read (relabel reflectPair (table q)) ↔
          colour (.inr 0) = colour (.inr 1)) := by
  apply (reconstruction (by decide) tripod_injective tripod_splayed tripod_untied fused).mono
  rintro q ⟨lock,inj,mem,test⟩
  have cand := tripod_candidate fused
  have diff := test _ _ _ (marks 3 fused true) (orbit_faithful _) _ cand
  refine ⟨lock,inj,mem,diff.1,?_,?_⟩
  · intro eq
    have h := diff.2.mp (congrArg _ eq)
    exact reflectPair_ne (((allowed_iff (by decide) reflectPair).mp h.1).resolve_right
      (by simp))
  intro colour Y read faith
  exact (test ⟨colour,edge fused⟩ Y read (marks 3 fused true) faith _ cand).2.trans
    (colour_test fused colour)

assert_kernel_only tripod_comparison
assert_kernel_only tripod_injective
assert_kernel_only tripod_splayed
assert_kernel_only tripod_untied
assert_kernel_only reflectPair_ne
assert_kernel_only tripod_candidate

end
end TetraStereo.Combinatorics.RingBoundary.Flex.Twins
