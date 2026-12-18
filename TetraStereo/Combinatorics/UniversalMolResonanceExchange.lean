import TetraStereo.Combinatorics.UniversalMolResonanceOctahedronKernel

/-!
# An eigenstate criterion from the four alternating loops

Sign convention H = ∑ Jᵢⱼ Sᵢ · Sⱼ, using 4 Sᵢ · Sⱼ = 2 Swapᵢⱼ - 1
for spin ½. The twelve real weights are arbitrary. The support of the
operator is fixed independently of the choice of pairing expansion.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron

def D := delta 0
def swapAt (s : Config) (e : Edge) : Config := s ∘ Equiv.swap e.1 e.2
def u (s : Config) (i j : Site) := D (swapAt s (i,j))

set_option maxHeartbeats 3000000 in
theorem swaps : ∀ s,
    u s 3 4 = -u s 0 1 ∧ u s 3 5 = -u s 0 2 ∧ u s 4 5 = -u s 1 2 ∧
    u s 1 3 = -u s 0 4 ∧ u s 2 3 = -u s 0 5 ∧ u s 2 4 = -u s 1 5 ∧
    u s 0 1 = -u s 0 5 - u s 1 5 ∧ u s 0 2 = -u s 0 4 + u s 1 5 ∧
    u s 1 2 = u s 0 4 + u s 0 5 := by decide +kernel

noncomputable section
abbrev Weight := Edge → ℝ

def exchange (J : Weight) (v : Config → ℤ) (s : Config) : ℝ :=
  (model.map fun e => J e * (2 * (v (swapAt s e) : ℝ) - v s)).sum / 4

def energy (J : Weight) := - (model.map J).sum / 4
def cost (J : Weight) (m : Matching) := J m.1 + J m.2.1 + J m.2.2
def gap (J : Weight) (i : Cycle) := cost J (pos i) - cost J (neg i)

theorem fourth (J : Weight) : gap J 3 = gap J 0 - gap J 1 - gap J 2 := by
  change J (0,4) + J (1,5) + J (2,3) - (J (0,5) + J (1,3) + J (2,4)) =
    (J (0,1) + J (2,3) + J (4,5) - (J (0,5) + J (1,2) + J (3,4))) -
    (J (0,1) + J (2,4) + J (3,5) - (J (0,2) + J (1,5) + J (3,4))) -
    (J (0,2) + J (1,3) + J (4,5) - (J (0,4) + J (1,2) + J (3,5)))
  ring

theorem residual (J : Weight) (s : Config) :
    exchange J D s = energy J * D s -
      (gap J 0 * u s 0 5 + gap J 1 * u s 1 5 + gap J 2 * u s 0 4) / 2 := by
  obtain ⟨a,b,c,d,e,f,g,h,k⟩ := swaps s
  have U (i j : Site) : D (swapAt s (i,j)) = u s i j := rfl
  have g0 : gap J 0 = J (0,1) + J (2,3) + J (4,5) -
      (J (0,5) + J (1,2) + J (3,4)) := rfl
  have g1 : gap J 1 = J (0,1) + J (2,4) + J (3,5) -
      (J (0,2) + J (1,5) + J (3,4)) := rfl
  have g2 : gap J 2 = J (0,2) + J (1,3) + J (4,5) -
      (J (0,4) + J (1,2) + J (3,5)) := rfl
  simp only [exchange,energy,model,strong,base,weak,List.cons_append,List.nil_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,U,a,b,c,d,e,f,g,h,k,
    Int.cast_neg,Int.cast_add,Int.cast_sub,g0,g1,g2]
  ring

/-- An eigenvalue of this particular nonzero state. -/
def Eigen (J : Weight) (E : ℝ) := ∀ s, exchange J D s = E * D s

theorem eigen_iff (J : Weight) (E : ℝ) :
    Eigen J E ↔ (∀ i, cost J (pos i) = cost J (neg i)) ∧ E = energy J := by
  constructor
  · intro h
    have hp (i : Cycle) : exchange J D (probe i) = 0 := by
      have zero : ∀ j, D (probe j) = 0 := by decide +kernel
      rw [h,zero,Int.cast_zero,mul_zero]
    have h0 : gap J 0 = 0 := by
      have w := hp 0
      rw [residual,show D (probe 0) = 0 from rfl,show u (probe 0) 0 5 = 1 from rfl,
        show u (probe 0) 1 5 = 0 from rfl,show u (probe 0) 0 4 = 0 from rfl] at w
      norm_num at w
      linarith
    have h1 : gap J 1 = 0 := by
      have w := hp 1
      rw [residual,show D (probe 1) = 0 from rfl,h0,
        show u (probe 1) 1 5 = 1 from rfl,show u (probe 1) 0 4 = 0 from rfl] at w
      norm_num at w
      linarith
    have h2 : gap J 2 = 0 := by
      have w := hp 2
      rw [residual,show D (probe 2) = 0 from rfl,h0,h1,
        show u (probe 2) 0 4 = -1 from rfl] at w
      norm_num at w
      linarith
    constructor
    · intro i
      apply sub_eq_zero.mp
      change gap J i = 0
      have h3 : gap J 3 = 0 := by rw [fourth,h0,h1,h2]; ring
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have w := h ![false,false,true,false,true,true]
    rw [residual,h0,h1,h2,show D ![false,false,true,false,true,true] = -1 from live 0] at w
    simpa using w.symm
  rintro ⟨g,rfl⟩ s
  simp [residual,gap,g]

def couplings (x y z : ℝ) : Weight := fun e =>
  if e ∈ strong then x else if e ∈ base then y else z

theorem molecular (x y z : ℝ) : Eigen (couplings x y z) (-x - y/2 - 3*z/2) := by
  rw [eigen_iff]
  constructor
  · have pair : ∀ i,
        ((edges (pos i)).map fun e => if e ∈ strong then 1 else if e ∈ base then 2 else 3).Perm
          ((edges (neg i)).map fun e => if e ∈ strong then 1 else if e ∈ base then 2 else 3) := by
      decide +kernel
    intro i
    let f : ℕ → ℝ := fun t => if t = 1 then x else if t = 2 then y else z
    have q := List.Perm.sum_eq ((pair i).map f)
    have map (e : Edge) :
        f (if e ∈ strong then 1 else if e ∈ base then 2 else 3) = couplings x y z e := by
      unfold couplings
      split_ifs <;> rfl
    simpa only [edges,List.map_cons,List.map_nil,map,List.sum_cons,List.sum_nil,add_zero,
      cost,add_assoc] using q
  · simp [energy,model,base,strong,weak,couplings]
    ring

assert_kernel_only swaps
assert_kernel_only fourth
assert_kernel_only residual
assert_kernel_only eigen_iff
assert_kernel_only molecular
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
