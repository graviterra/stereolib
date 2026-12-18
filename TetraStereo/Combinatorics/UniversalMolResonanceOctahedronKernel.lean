import TetraStereo.Combinatorics.UniversalMolResonanceOctahedron

/-!
# Which edge deletions remove all ambiguity?

The four complementary pairs of matchings each supply a private spin
row. A fifth row fixes the sum of the four remaining free coefficients.
An arbitrary subfamily is ambiguous exactly when two pairs survive whole.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
open Finset
noncomputable section

abbrev Coeff := Cycle → ℝ

def state (a b : Coeff) (s : Config) : ℝ :=
  ∑ i, (a i * amp (pos i) s + b i * amp (neg i) s)

def probe : Cycle → Config :=
  ![![false,true,false,true,false,true], ![false,true,true,true,false,false],
    ![false,false,true,true,true,false], ![false,false,false,true,true,true]]

theorem rows : ∀ i j, amp (pos j) (probe i) = (if j = i then if i = 2 then -1 else 1 else 0) ∧
    amp (neg j) (probe i) = (if j = i then if i = 2 then -1 else 1 else 0) := by
  decide +kernel

theorem reading (a b : Coeff) (i : Cycle) :
    state a b (probe i) = (a i + b i) * (if i = 2 then -1 else 1) := by
  unfold state
  rw [sum_eq_single i]
  · rw [(rows i i).1,(rows i i).2,if_pos rfl]
    split_ifs <;> norm_num
    ring
  · intro j _ ne
    simp [(rows i j).1,(rows i j).2,ne]
  · simp

theorem reduce_state (a b : Coeff) (s : Config) :
    state a b s = (∑ i, (a i + b i) * amp (neg i) s) + (∑ i, a i) * delta 0 s := by
  rw [state,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [common 0 i,delta,Int.cast_sub]
  ring

theorem same_iff (a b c d : Coeff) : state a b = state c d ↔
    (∀ i, a i + b i = c i + d i) ∧ ∑ i, a i = ∑ i, c i := by
  constructor
  · intro eq
    have pair (i : Cycle) : a i + b i = c i + d i := by
      have h := congrFun eq (probe i)
      rw [reading,reading] at h
      split_ifs at h <;> norm_num at h <;> linarith
    have h := congrFun eq ![false,false,true,false,true,true]
    simp only [reduce_state,pair,live,add_right_inj] at h
    exact ⟨pair,by simpa using h⟩
  rintro ⟨pair,total⟩
  funext s
  simp only [reduce_state,pair,total]

def permitted (E : List Edge) (a b : Coeff) :=
  (∀ i, a i ≠ 0 → available E (pos i)) ∧ (∀ i, b i ≠ 0 → available E (neg i))

def Ambiguous (E : List Edge) : Prop :=
  ∃ a b c d, permitted E a b ∧ permitted E c d ∧ (a ≠ c ∨ b ≠ d) ∧
    state a b = state c d ∧ state a b ≠ 0

def intact (E : List Edge) (i : Cycle) : Bool :=
  available E (pos i) && available E (neg i)

def pick (i : Cycle) : Coeff := fun j => if j = i then 1 else 0

theorem picked (i : Cycle) (s : Config) :
    state (pick i) (-pick i) s = (delta 0 s : ℝ) := by
  simp [reduce_state,pick]

theorem two (E : List Edge) (i j : Cycle) (ne : i ≠ j)
    (hi : intact E i) (hj : intact E j) : Ambiguous E := by
  have ok (k : Cycle) (h : intact E k) : permitted E (pick k) (-pick k) := by
    simp only [intact,Bool.and_eq_true] at h
    obtain ⟨x,y⟩ := h
    constructor
    · intro l hl
      by_cases e : l = k
      · exact e.symm ▸ x
      simp [pick,e] at hl
    · intro l hl
      by_cases e : l = k
      · exact e.symm ▸ y
      simp [pick,e] at hl
  refine ⟨_,_,_,_,ok i hi,ok j hj,.inl ?_,?_,?_⟩
  · intro e
    simpa [pick,ne] using congrFun e i
  · funext s
    rw [picked,picked]
  · intro e
    have h := congrFun e ![false,false,true,false,true,true]
    simp [picked,live] at h

theorem criterion (E : List Edge) :
    Ambiguous E ↔ ∃ i j, i ≠ j ∧ intact E i ∧ intact E j := by
  refine ⟨?_,fun ⟨i,j,n,h,k⟩ => two E i j n h k⟩
  rintro ⟨a,b,c,d,ha,hc,ne,eq,_⟩
  obtain ⟨pairs,total⟩ := (same_iff ..).mp eq
  have whole (i : Cycle) (h : a i ≠ c i) : intact E i := by
    rw [intact,Bool.and_eq_true]
    constructor
    · by_cases t : a i = 0
      · exact hc.1 i (t ▸ h.symm)
      exact ha.1 i t
    · by_cases t : b i = 0
      · apply hc.2 i
        intro u
        exact h (by linarith only [pairs i,t,u])
      exact ha.2 i t
  have diff : ∃ i, a i ≠ c i := by
    by_contra! bad
    exact ne.elim (fun h => h (funext bad)) (fun h =>
      h (funext fun i => by linarith only [pairs i,bad i]))
  obtain ⟨i,hi⟩ := diff
  by_contra none
  have vanish (j : Cycle) (_ : j ∈ univ) (n : j ≠ i) : a j - c j = 0 := by
    by_contra t
    exact none ⟨i,j,n.symm,whole i hi,whole j (sub_ne_zero.mp t)⟩
  have zero : ∑ j, (a j - c j) = 0 := by rw [sum_sub_distrib,total,sub_self]
  rw [sum_eq_single_of_mem i (mem_univ _) vanish] at zero
  exact hi (sub_eq_zero.mp zero)

/-- Concrete finite molecule. All four differences are available. -/
theorem vanadium : Ambiguous model ∧ ∀ i, intact model i := by
  have h : ∀ i, intact model i := by decide +kernel
  exact ⟨two model 0 1 (by decide) (h 0) (h 1),h⟩

assert_kernel_only rows
assert_kernel_only reading
assert_kernel_only reduce_state
assert_kernel_only same_iff
assert_kernel_only picked
assert_kernel_only two
assert_kernel_only criterion
assert_kernel_only vanadium
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
