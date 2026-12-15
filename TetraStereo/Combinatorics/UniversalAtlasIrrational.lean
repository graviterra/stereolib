import TetraStereo.Combinatorics.UniversalAtlasDecision
import TetraStereo.Combinatorics.UniversalAtlasHeight
import Mathlib.NumberTheory.Real.Irrational

/-!
# Three rational rows with no rational completion

Use the origin and the first two unit vectors as the anchor triangle.
The last two sites project to the origin, with heights of magnitude
1 and √2. The hidden squared distance must be 3 − 2√2 or 3 + 2√2.
Both choices give injective real placements. The rational packet
verifier necessarily rejects every packet for these observations.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.IrrationalRows

open HexagonStrip Height
open scoped InnerProductSpace

abbrev Label := Fin 5

def T {K : Type} [Semiring K] (u : K) : Label → Label → K :=
  ![![0,1,1,1,2],![1,0,2,2,3],![1,2,0,2,3],![1,2,2,0,u],![2,3,3,u,0]]

def O : Observations Label := fun i j => if i.val < 3 then some (T (0:ℚ) i j) else none

def observed (D : Label → Label → ℝ) :=
  ∀ i j d, O i j = some d → D i j = (d:ℝ)

theorem supplied (u : ℝ) : observed (T u) := by
  intro i j d h
  unfold O at h
  split at h
  · have hd := Option.some.inj h
    subst d
    rename_i hi
    fin_cases i <;> norm_num at hi <;> fin_cases j <;> norm_num [T]
  contradiction

noncomputable section

def p (z : ℝ) : Label → V :=
  ![!₂[0,0,0],!₂[1,0,0],!₂[0,1,0],!₂[0,0,1],!₂[0,0,z]]

theorem distances (z : ℝ) (hz : z^2 = 2) (i j : Label) :
    table (p z) i j = T (3-2*z) i j := by
  rw [table,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> norm_num [p,T,Fin.sum_univ_succ]
  all_goals nlinarith only [hz]

theorem distinct (z : ℝ) (hz : z^2 = 2) : Function.Injective (p z) := by
  have zero : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  have one : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
  intro i j eq
  have x := congrArg (fun v : V => v 0) eq
  have y := congrArg (fun v : V => v 1) eq
  have w := congrArg (fun v : V => v 2) eq
  have third (a b c : ℝ) : ![a,b,c] (2:Fin 3) = c := rfl
  fin_cases i <;> fin_cases j <;>
    first | rfl | solve | norm_num [p] at x | norm_num [p] at y |
      norm_num [p,third,zero,one,zero.symm,one.symm] at w

theorem complete (z : ℝ) (hz : z^2 = 2) : Global (T (3-2*z)) [] :=
  ⟨p z,distances z hz,distinct z hz,by simp⟩

theorem real_completion :
    ∃ D, Global D [] ∧ ∀ i j d, O i j = some d → D i j = (d:ℝ) :=
  ⟨_,complete (Real.sqrt 2) (Real.sq_sqrt (by norm_num)),supplied _⟩

private theorem area_one (z : ℝ) : area (p z) 0 1 2 = 1 := by
  change area (fun i => p z i) 0 1 2 = _
  let a : V := !₂[1,0,0]
  let b : V := !₂[0,1,0]
  change ⟪a-0,a-0⟫_ℝ * ⟪b-0,b-0⟫_ℝ - ⟪a-0,b-0⟫_ℝ * ⟪b-0,a-0⟫_ℝ = _
  simp only [sub_zero,PiLp.inner_apply]
  norm_num [a,b,Fin.sum_univ_succ]

private theorem volumes (z : ℝ) : vol (p z) 0 1 2 3 = 1 ∧ vol (p z) 0 1 2 4 = z := by
  change det ((!₂[1,0,0]:V)-0) ((!₂[0,1,0]:V)-0) ((!₂[0,0,1]:V)-0) = 1 ∧
    det ((!₂[1,0,0]:V)-0) ((!₂[0,1,0]:V)-0) ((!₂[0,0,z]:V)-0) = z
  simp [det]

theorem forced {D : Label → Label → ℝ} (g : Global D []) (obs : observed D) :
    D 3 4 = 3-2*Real.sqrt 2 ∨ D 3 4 = 3+2*Real.sqrt 2 := by
  obtain ⟨q,dist,_⟩ := g
  let z := Real.sqrt 2
  have hz : z^2 = 2 := Real.sq_sqrt (by norm_num)
  have rows : Rows 0 1 2 (p z) q := by
    intro i hi j
    have lt : i.val < 3 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl <;> decide
    have e : O i j = some (T (0:ℚ) i j) := if_pos lt
    rw [distances z hz,supplied _ i j _ e,table,dist,obs i j _ e]
  obtain ⟨a,b⟩ := volumes z
  have sq : (vol q 0 1 2 3 * vol q 0 1 2 4)^2 = z^2 := by
    rw [mul_pow,← rows.squared,← rows.squared,a,b,one_pow,one_mul]
  have eq := rows.delta 3 4
  have xy : table (p z) 3 4 = 3-2*z := distances z hz 3 4
  have qxy : table q 3 4 = D 3 4 := dist 3 4
  rw [a,b,area_one,xy,qxy] at eq
  change D 3 4 = 3-2*z ∨ D 3 4 = 3+2*z
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · left; linarith only [eq,h]
  right; linarith only [eq,h]

theorem values_iff (u : ℝ) :
    (∃ D, Global D [] ∧ observed D ∧ D 3 4 = u) ↔
      u = 3-2*Real.sqrt 2 ∨ u = 3+2*Real.sqrt 2 := by
  constructor
  · rintro ⟨D,g,obs,rfl⟩
    exact forced g obs
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rintro (rfl|rfl)
  · exact ⟨_,complete _ sq,supplied _,rfl⟩
  refine ⟨_,complete (-Real.sqrt 2) (by rw [neg_sq,sq]),supplied _,?_⟩
  change 3-2*(-Real.sqrt 2) = _
  ring

theorem no_rational : ¬ ∃ B, Matches O B ∧ Global (liftQ B) [] := by
  rintro ⟨B,m,g⟩
  have obs : observed (liftQ B) := fun i j d e => congrArg (fun x : ℚ => (x:ℝ)) (m i j d e)
  rcases forced g obs with h|h
  · apply irrational_sqrt_two.ne_rat ((3-B 3 4)/2)
    unfold liftQ at h
    push_cast
    linarith only [h]
  apply irrational_sqrt_two.ne_rat ((B 3 4-3)/2)
  unfold liftQ at h
  push_cast
  linarith only [h]

theorem no_packet (o : Label) : ¬ ∃ w, (packetM o [] O w).out = true :=
  mt (rational_iff o [] O).mp no_rational

assert_kernel_only real_completion
assert_kernel_only forced
assert_kernel_only values_iff
assert_kernel_only no_rational
assert_kernel_only no_packet

end
end TetraStereo.Combinatorics.UniversalStereo.Atlas.IrrationalRows
