import TetraStereo.Combinatorics.HexagonNormal

/-!
# Geometry for length-constrained hinge extension

Distinct vertices, no three collinear sites and skew disjoint edges are
geometric requirements on the placement we construct. The additional
nonorthogonality test on disjoint edges is a construction invariant.
It leaves the angles of incident edges unrestricted, including 90 degrees.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Bent (a b c : V) := cp (b-a) (c-a) ≠ 0
def Far (a b c d : V) := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

def Skew (a b c d : V) := det (b-a) (c-a) (d-a) ≠ 0
def Good (a b c d : V) := Skew a b c d ∧ ⟪b-a,d-c⟫_ℝ ≠ 0

structure Scene where
  sites : List V
  bars : List (V × V)

def Scene.Links (G : Scene) (a b : V) := (a,b) ∈ G.bars

structure Clean (G : Scene) : Prop where
  ends : ∀ {a b}, G.Links a b → a ∈ G.sites ∧ b ∈ G.sites ∧ a ≠ b
  bent : ∀ {a b c : V}, a ∈ G.sites → b ∈ G.sites → c ∈ G.sites →
    a ≠ b → a ≠ c → b ≠ c → Bent a b c
  good : ∀ {a b c d : V}, G.Links a b → G.Links c d → Far a b c d → Good a b c d

variable {a b c d x : V}

theorem normal_dot (a b c : V) : ⟪cp a b,c⟫_ℝ = det c a b := by
  simp [cp,det,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem normal_left (a b : V) : ⟪cp a b,a⟫_ℝ = 0 := by
  rw [normal_dot]
  unfold det
  ring

theorem normal_right (a b : V) : ⟪cp a b,b⟫_ℝ = 0 := by
  rw [normal_dot]
  unfold det
  ring

theorem normal_nonparallel (h : a ≠ 0) (e : ⟪a,b⟫_ℝ = 0) : ¬ ∃ t : ℝ, a = t • b := by
  rintro ⟨t,eq⟩
  apply h
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    ⟪a,a⟫_ℝ = ⟪a,t • b⟫_ℝ := by rw [← eq]
    _ = 0 := by rw [real_inner_smul_right,e,mul_zero]

theorem parallel_of_normal_zero (h : a ≠ 0) (e : cp a b = 0) :
    ∃ t : ℝ, b = t • a := by
  have f : cp a (cp a b) = 0 := by rw [e]; ext i; fin_cases i <;> simp [cp]
  rw [triple_cp,real_inner_self_eq_norm_sq,sub_eq_zero] at f
  refine ⟨⟪a,b⟫_ℝ / ‖a‖^2,?_⟩
  rw [div_eq_inv_mul,mul_smul,f,inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))]

theorem Bent.swap (h : Bent a b c) : Bent b a c := by
  have e : cp (a-b) (c-b) = -cp (b-a) (c-a) := by
    ext i
    fin_cases i <;> simp [cp] <;> ring
  exact show cp (a-b) (c-b) ≠ 0 from e.symm ▸ neg_ne_zero.mpr h

theorem Bent.flip (h : Bent a b c) : Bent a c b := by
  have e : cp (c-a) (b-a) = -cp (b-a) (c-a) := by
    ext i
    fin_cases i <;> simp [cp] <;> ring
  exact show cp (c-a) (b-a) ≠ 0 from e.symm ▸ neg_ne_zero.mpr h

theorem Bent.not_parallel (h : Bent a b c) (t : ℝ) : c-a ≠ t • (b-a) := by
  intro e
  apply h
  rw [e]
  ext i
  fin_cases i <;> simp [cp] <;> ring

theorem Bent.strict (h : Bent a b c) (ab : a ≠ b) : ‖b-c‖ < ‖a-b‖ + ‖a-c‖ := by
  rw [norm_sub_rev a b,← sub_add_sub_cancel b a c]
  refine lt_of_le_of_ne (norm_add_le _ _) fun e => ?_
  have g := norm_add_eq_iff_real.mp e
  apply h.not_parallel (-‖a-c‖ / ‖b-a‖)
  have ne : ‖b-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ab.symm)
  rw [div_eq_inv_mul,mul_smul,neg_smul,g,← smul_neg,neg_sub,inv_smul_smul₀ ne]

theorem Far.symm (h : Far a b c d) : Far c d a b := ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

theorem Far.rev (h : Far a b c d) : Far b a c d := ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

theorem Good.symm (h : Good a b c d) : Good c d a b := by
  refine ⟨fun e => h.1 ?_,by rw [real_inner_comm]; exact h.2⟩
  unfold det at e ⊢
  simp only [PiLp.sub_apply] at e ⊢
  linear_combination e

theorem Good.rev (h : Good a b c d) : Good b a c d := by
  constructor
  · intro e
    apply h.1
    unfold det at e ⊢
    simp only [PiLp.sub_apply] at e ⊢
    linear_combination -e
  rw [← neg_sub b a,inner_neg_left]
  exact neg_ne_zero.mpr h.2

theorem Skew.not_parallel (h : Skew a b c d) (t : ℝ) : d-c ≠ t • (b-a) := by
  intro e
  apply h
  rw [show d-a = t • (b-a)+(c-a) from by rw [← e]; abel]
  simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem Skew.disjoint (h : Skew a b c d) (s t : ℝ) :
    a + s • (b-a) ≠ c + t • (d-c) := by
  intro e
  let n := cp (c-a) (d-a)
  have q : s • (b-a) = (c-a)+ t • ((d-a)-(c-a)) := by
    rw [sub_sub_sub_cancel_right]
    exact by rw [← add_left_cancel_iff (a:=a),e,← add_assoc,add_sub_cancel]
  have s0 : s = 0 := by
    have g : ⟪n,(c-a)+ t • ((d-a)-(c-a))⟫_ℝ = 0 := by
      unfold n
      rw [inner_add_right,real_inner_smul_right,normal_left,
        inner_sub_right,normal_left,normal_right]
      ring
    rw [← q,real_inner_smul_right] at g
    exact (mul_eq_zero.mp g).resolve_right (by unfold n; rw [normal_dot]; exact h)
  have u : c-a = (-t) • (d-c) := by
    rw [s0,zero_smul,sub_sub_sub_cancel_right] at q
    rw [neg_smul,eq_neg_iff_add_eq_zero]
    exact q.symm
  apply h
  rw [show d-a = d-c+(c-a) from by abel,u]
  simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

assert_kernel_only Bent.strict
assert_kernel_only Good.symm
assert_kernel_only Good.rev
assert_kernel_only Skew.not_parallel
assert_kernel_only Skew.disjoint
end
end TetraStereo.Combinatorics.Universal.Hinge
