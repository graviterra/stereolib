import TetraStereo.Engine.RingRotorSplitBiasNewLPosition

/-! # First visits to the extrema, including returns to an old endpoint -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

/-- Orient upward toward the current extending endpoint. -/
def toward (w : Bits) (q : Bool) (t : ℕ) : ℤ := if q then position w t else -position w t

/-- At time t the oriented path first reaches a new high, and its minimum
was first attained at time e. Ties at that minimum leave e unchanged. -/
structure Ends (x : ℕ → ℤ) (j t e : ℕ) : Prop where
  prior : e < t
  width : x t - x e = (j:ℤ)
  span : ∀ u < t, x e ≤ x u ∧ x u < x t
  first : ∀ u < e, x e < x u

theorem leg_path {w : Bits} {q b : Bool} {j t n : ℕ}
    (h : mirror q (drop t w) ∈ passage j (b,n)) :
    let x := toward w q
    0 < n ∧ (x t - x (t+n) = if b then (j:ℤ)+1 else -1) ∧
      ∀ v, t ≤ v → v < t+n → 0 ≤ x t - x v ∧ x t - x v ≤ j := by
  have hh : hit (j+2) n 1 (take n (mirror q (drop t w))) = some b := h
  have hn : 0 < n := by
    by_contra! h'
    have : n = 0 := by omega
    subst n
    simp [hit] at hh
  have he (u : ℕ) :
      position (mirror q (drop t w)) u = toward w q t - toward w q (t+u) := by
    rw [local_position]
    cases q <;> simp [toward]
    omega
  obtain ⟨hf,hi⟩ := hit_path hh
  rw [he] at hf
  refine ⟨hn,?_,?_⟩
  · cases b <;> simp at hf ⊢ <;> omega
  intro v hv hv'
  have hu := hi (v-t) (by omega)
  rw [he,Nat.add_sub_of_le hv] at hu
  omega

theorem Ends.extend {w : Bits} {q b : Bool} {j t e n : ℕ}
    (ho : Ends (toward w q) j t e)
    (h : mirror q (drop t w) ∈ passage j (b,n)) :
    Ends (toward w (adjust b q)) (j+1) (t+n) (if b then t else e) := by
  obtain ⟨hn,hf,hi⟩ := leg_path h
  obtain ⟨hp,hw,hs,he⟩ := ho
  have hall (v : ℕ) (hv : v < t+n) :
      toward w q e ≤ toward w q v ∧ toward w q v ≤ toward w q t := by
    rcases lt_or_ge v t with hvt | hvt
    · exact ⟨(hs v hvt).1, (hs v hvt).2.le⟩
    have h' := hi v hvt hv
    omega
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,adjust] at hf ⊢
    refine ⟨by omega,by omega,?_,he⟩
    intro v hv
    have := hall v hv
    omega
  have hflip : toward w (adjust true q) = fun u => -toward w q u := by
    ext u
    cases q <;> simp [toward,adjust]
  rw [hflip]
  simp only [↓reduceIte] at hf ⊢
  refine ⟨by omega,by omega,?_,?_⟩
  · intro v hv
    have := hall v hv
    omega
  intro v hv
  have := hs v hv
  omega

assert_kernel_only leg_path
assert_kernel_only Ends.extend
end TetraStereo.Engine.RingSaddle.Lattice.Walk
