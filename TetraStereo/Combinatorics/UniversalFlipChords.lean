import TetraStereo.Combinatorics.UniversalFlipPlaneEmbedded

/-!
# When two contacts have different centers

Divide the perimeter into four consecutive chains with equal total
ordinary length. The numbers of edges and individual lengths may differ
in all four. The exact Pareto frontier of the two crossing chord lengths
is a quarter circle. Single-center maxima cannot in general coexist.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Chords
open HexagonStrip FlipPlane Set

def Chain : List ℝ → V → V → Prop
  | [], a, b => a = b
  | x::xs, a, b => ∃ c, ‖a-c‖ = x ∧ Chain xs c b

theorem chain_bound {xs : List ℝ} {a b : V} (h : Chain xs a b) :
    ‖a-b‖ ≤ xs.sum := by
  induction xs generalizing a with
  | nil =>
    change a = b at h
    simp [h]
  | cons x xs ih =>
    obtain ⟨c,d,e⟩ := h
    rw [List.sum_cons,← d]
    have gap := dist_triangle a c b
    simp only [dist_eq_norm] at gap
    exact gap.trans (add_le_add le_rfl (ih e))

private theorem ray (xs : List ℝ) (pos : ∀ x ∈ xs, 0 < x)
    (a u : V) (unit : ‖u‖ = 1) : Chain xs a (a + xs.sum • u) := by
  induction xs generalizing a with
  | nil => simp [Chain]
  | cons x xs ih =>
    refine ⟨a + x • u,?_,?_⟩
    · rw [← sub_sub,sub_self,zero_sub,norm_neg,norm_smul,unit,mul_one,Real.norm_eq_abs,
        abs_of_pos (pos x List.mem_cons_self)]
    rw [List.sum_cons,add_smul,← add_assoc]
    exact ih (fun t ht => pos _ (List.mem_cons_of_mem _ ht)) _

theorem straight {xs : List ℝ} (pos : ∀ x ∈ xs, 0 < x) {a b : V}
    (len : 0 < xs.sum) (h : ‖a-b‖ = xs.sum) : Chain xs a b := by
  let u := xs.sum⁻¹ • (b-a)
  have unit : ‖u‖ = 1 := by
    rw [show u = xs.sum⁻¹ • (b-a) from rfl,norm_smul,norm_sub_rev,h,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr len),inv_mul_cancel₀ len.ne']
  have tip : a + xs.sum • u = b := by
    rw [show u = xs.sum⁻¹ • (b-a) from rfl,smul_inv_smul₀ len.ne',add_sub_cancel]
  exact tip ▸ ray xs pos a u unit

structure Quarters (a b c d : List ℝ) (L : ℝ) : Prop where
  positive : 0 < L
  lengths : a.sum = L ∧ b.sum = L ∧ c.sum = L ∧ d.sum = L
  entries : ∀ t ∈ a ++ b ++ c ++ d, 0 < t

def Around (a b c d : List ℝ) (p : Flip.Pose) : Prop :=
  Chain a (p 0) (p 1) ∧ Chain b (p 1) (p 2) ∧
  Chain c (p 2) (p 3) ∧ Chain d (p 3) (p 0)

variable {a b c d : List ℝ} {L : ℝ} {p : Flip.Pose}

theorem budget (h : Quarters a b c d L) (walk : Around a b c d p) :
    ‖p 0-p 2‖^2 + ‖p 1-p 3‖^2 ≤ 4*L^2 := by
  have e {xs : List ℝ} {x y : V} (z : Chain xs x y) (t : xs.sum = L) :
      ‖x-y‖^2 ∈ Icc 0 (L^2) :=
    ⟨sq_nonneg _,(sq_le_sq₀ (norm_nonneg _) h.positive.le).mpr ((chain_bound z).trans_eq t)⟩
  obtain ⟨A,B,C,D⟩ := h.lengths
  obtain ⟨w,x,y,z⟩ := walk
  have f : Fits 0 (L^2) (‖p 0-p 2‖^2) (‖p 0-p 2‖^2) (‖p 1-p 3‖^2) (‖p 1-p 3‖^2) p :=
    ⟨e w A,e x B,e y C,e z D,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  exact f.upper

theorem two_contacts (h : Quarters a b c d L) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∃ p, Around a b c d p ∧ u ≤ ‖p 0-p 2‖ ∧ v ≤ ‖p 1-p 3‖) ↔ u^2+v^2 ≤ 4*L^2 := by
  constructor
  · rintro ⟨q,w,ac,bd⟩
    exact (add_le_add ((sq_le_sq₀ hu (norm_nonneg _)).mpr ac)
      ((sq_le_sq₀ hv (norm_nonneg _)).mpr bd)).trans (budget h w)
  intro cap
  have f := rhombus_fits (x := u^2) (y := 4*L^2-u^2) (sq_nonneg u)
    (by linarith only [cap,sq_nonneg v])
  rw [show (u^2+(4*L^2-u^2))/4 = L^2 by ring] at f
  obtain ⟨ab,bc,cd,da,ac,bd⟩ := f
  have part {xs : List ℝ} {x y : V} (pos : ∀ t ∈ xs, 0 < t)
      (len : xs.sum = L) (edge : ‖x-y‖^2 ∈ Icc (L^2) (L^2)) : Chain xs x y := by
    apply straight pos (len.symm ▸ h.positive)
    rw [len]
    exact (sq_eq_sq₀ (norm_nonneg _) h.positive.le).mp (le_antisymm edge.2 edge.1)
  obtain ⟨A,B,C,D⟩ := h.lengths
  refine ⟨_,⟨part ?_ A ab,part ?_ B bc,part ?_ C cd,part ?_ D da⟩,
    (sq_le_sq₀ hu (norm_nonneg _)).mp ac.1,(sq_le_sq₀ hv (norm_nonneg _)).mp ?_⟩
  all_goals first | (intro t ht; exact h.entries _ (by simp [ht])) | linarith only [cap,bd.1]

/-- Either 1.5 L requirement is feasible alone. They conflict together. -/
theorem incompatible (h : Quarters a b c d L) :
    (∃ p, Around a b c d p ∧ (3/2)*L ≤ ‖p 0-p 2‖) ∧
    (∃ p, Around a b c d p ∧ (3/2)*L ≤ ‖p 1-p 3‖) ∧
    ¬ ∃ p, Around a b c d p ∧ (3/2)*L ≤ ‖p 0-p 2‖ ∧ (3/2)*L ≤ ‖p 1-p 3‖ := by
  have nn : 0 ≤ (3/2)*L := mul_nonneg (by norm_num) h.positive.le
  have pos := sq_pos_of_pos h.positive
  obtain ⟨x,w,e,_⟩ := (two_contacts h nn le_rfl).mpr (by linarith only [pos])
  obtain ⟨y,z,_,f⟩ := (two_contacts h le_rfl nn).mpr (by linarith only [pos])
  exact ⟨⟨x,w,e⟩,⟨y,z,f⟩,fun ok => by linarith only [pos,(two_contacts h nn nn).mp ok]⟩

assert_kernel_only chain_bound
assert_kernel_only straight
assert_kernel_only budget
assert_kernel_only two_contacts
assert_kernel_only incompatible

end TetraStereo.Combinatorics.Universal.Flip.Chords
