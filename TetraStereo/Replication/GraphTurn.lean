import TetraStereo.Replication.GraphSplit

/-!
# Replacing two-way edges by orientations

Split a mixed edge of minimum endpoint weight. Its external inputs
are all earlier than either endpoint. They stay bounded separately
in the two branches, while all later vertices need only an average bound.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
  {G : Graph I} {L : I → I → ℝ} {x d : I → ℝ} {i j : I}

/-- The new edge points from j to i. -/
def turn (L : I → I → ℝ) (i j : I) (q : ℕ) (u v : I) : ℝ :=
  if u = i ∧ v = j then q else if u = j ∧ v = i then 0 else L u v

omit [Fintype I] in
theorem turned (h : Form G L) (e : i ≠ j) : Form G (turn L i j (G.q i j)) := by
  constructor
  · intro u
    by_cases a : u = i
    · subst u; simp [turn,e,h.1]
    · simp [turn,a,h.1]
  intro u v
  by_cases a : u = i ∧ v = j
  · obtain ⟨rfl,rfl⟩ := a
    simpa [turn,e,e.symm] using pure (G.q u v)
  by_cases b : u = j ∧ v = i
  · obtain ⟨rfl,rfl⟩ := b
    rw [G.symm]
    simpa [turn,e,e.symm] using (pure (G.q v u)).swap
  have c : ¬ (v = i ∧ u = j) := fun g => b g.symm
  have d : ¬ (v = j ∧ u = i) := fun g => a g.symm
  simpa only [turn, if_neg a, if_neg b, if_neg c, if_neg d] using h.2 u v

omit [Fintype I] in
theorem fewer {Q : ℕ} (e : i ≠ j) {u v : I}
    (h : Mixed (turn L i j Q) u v) : Mixed L u v ∧ u ≠ i ∨ Mixed L i v ∧ u = i ∧ v ≠ j := by
  by_cases a : u = i
  · subst u
    by_cases b : v = j
    · subst v
      simp [Mixed,turn,e,e.symm] at h
    · exact Or.inr ⟨by simpa [Mixed,turn,e,b] using h,rfl,b⟩
  · by_cases b : u = j ∧ v = i
    · obtain ⟨rfl,rfl⟩ := b
      simp [Mixed,turn,e,e.symm] at h
    · have c : ¬ (v = i ∧ u = j) := fun g => b g.symm
      exact Or.inl ⟨by simpa [Mixed,turn,a,b,c] using h,a⟩

lemma ready_turn (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (hm : Mixed L i j) : Ready G (turn L i j (G.q i j)) (reset d i j) := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have avoid (u v) (m : Mixed (turn L i j (G.q i j)) u v) : u ≠ i ∧ u ≠ j := by
    rcases fewer e m with ⟨mu,ui⟩ | ⟨mu,_,vj⟩
    · refine ⟨ui,?_⟩
      intro t
      subst u
      have vv := h.pair hx he mu (show Mixed L j i from ⟨hm.2,hm.1⟩)
      subst v
      simp [Mixed, turn, e.symm] at m
    · exact (vj (h.pair hx he mu hm)).elim
  refine ⟨turned h.form e,reset_pos h i j,?_,?_⟩
  · intro u v m
    obtain ⟨ui,uj⟩ := avoid _ _ m
    obtain ⟨vi,vj⟩ := avoid v u ⟨m.2,m.1⟩
    simp [Mixed,turn,ui,uj,vi,vj] at m
    simpa [turn,reset,ui,uj,vi,vj] using h.mixed u v m
  · intro u no
    unfold reset
    split
    · exact le_rfl
    · rename_i ne
      push Not at ne
      apply h.pure
      intro v mv
      exact no v (by simpa [Mixed,turn,ne.1,ne.2] using mv)

def ext (L : I → I → ℝ) (x : I → ℝ) (i j : I) :=
  1 + ∑ k ∈ univ.erase j, L i k * x k

lemma ext_eq (he : supply d L x = x) (i j : I) :
    ext L x i j = 1 + x i - d i - L i j * x j := by
  have e := congrFun he i
  unfold supply at e
  rw [← add_sum_erase _ _ (mem_univ j)] at e
  unfold ext
  linarith

lemma ext_turn (e : i ≠ j) (Q : ℕ) (y : I → ℝ) :
    supply (reset d i j) (turn L i j Q) y i = ext L y i j + Q*y j ∧
    supply (reset d i j) (turn L i j Q) y j = ext L y j i := by
  constructor
  · unfold supply ext
    rw [← add_sum_erase _ _ (mem_univ j)]
    have z : (∑ k ∈ univ.erase j, turn L i j Q i k*y k) =
        ∑ k ∈ univ.erase j, L i k*y k := by
      exact sum_congr rfl fun k hk => by simp [turn,e,(mem_erase.mp hk).1]
    rw [z]
    simp [turn,reset]; ring
  · unfold supply ext
    rw [← add_sum_erase _ _ (mem_univ i)]
    have z : (∑ k ∈ univ.erase i, turn L i j Q j k*y k) =
        ∑ k ∈ univ.erase i, L j k*y k := by
      exact sum_congr rfl fun k hk => by simp [turn,e.symm,(mem_erase.mp hk).1]
    rw [z]
    simp [turn,e.symm,reset]

lemma untouched (u : I) (a : u ≠ i) (b : u ≠ j) (Q : ℕ) (y : I → ℝ) :
    supply (reset d i j) (turn L i j Q) y u = supply d L y u := by simp [supply,reset, turn,a,b]

lemma early_ext (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (hm : Mixed L i j) (hij : ext L x i j ≤ x j)
    {t : ℝ} (ht : t = min (x i) (x j))
    {y : I → ℝ} (hy : ∀ k, x k < t → y k ≤ x k) :
    ext L y i j ≤ ext L x i j := by
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k hk
  rcases (h.form.2 i k).cell.nn.eq_or_lt with z|z
  · rw [← z, zero_mul, zero_mul]
  have u : ¬ Mixed L i k := fun m => (mem_erase.mp hk).1
    (h.pair hx he m hm)
  have b := single_le_sum (s := univ.erase j) (f := fun a => L i a*x a)
    (fun a _ => mul_nonneg (h.form.2 i a).cell.nn (hx a)) hk
  have kx := le_mul_of_one_le_left (hx k) (at_least_one h.form z u)
  have v : x k < ext L x i j := by unfold ext; linarith
  have w : x k < x i :=
    kx.trans_lt (by linarith [h.row hx he i k,h.pos i])
  rw [ht] at hy
  exact mul_le_mul_of_nonneg_left (hy k (lt_min w (v.trans_le hij))) z.le

omit [DecidableEq I] in
lemma early_step (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    {t : ℝ} (ht : ∀ u v, Mixed L u v → t ≤ x u)
    {y : I → ℝ} (hy : ∀ k, x k < t → y k ≤ x k) (u : I) (hu : x u < t) :
    supply d L y u ≤ x u := by
  refine le_trans ?_ (congrFun he u).le
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k _
  rcases (h.form.2 u k).cell.nn.eq_or_lt with z|z
  · rw [← z, zero_mul, zero_mul]
  have b := at_least_one h.form z (fun w => hu.not_ge (ht _ _ w))
  have v := (le_mul_of_one_le_left (hx k) b).trans_lt (show L u k*x k < x u by linarith [h.row hx he u k,h.pos u])
  exact mul_le_mul_of_nonneg_left (hy k (v.trans hu)) z.le

omit [DecidableEq I] in
lemma average (h : Ready G L d) (he : supply d L x = x)
    {p r : ℝ} {y z : I → ℝ} (hb : ∀ k, p*y k + r*z k ≤ (p+r)*x k) (u : I) :
    p*supply d L y u + r*supply d L z u ≤ (p+r)*x u := by
  have w := sum_le_sum (s := univ) fun k _ =>
    mul_le_mul_of_nonneg_left (hb k) (h.form.2 u k).cell.nn
  have e : (p+r)*x u = (p+r)*supply d L x u := by rw [he]
  rw [e]
  simp only [supply, mul_add, mul_sum] at *
  simp only [mul_left_comm (L u _), sum_add_distrib] at w
  linarith


/-- Choose a mixed pair whose first endpoint has least weight among
all vertices incident to a mixed edge. -/
theorem branch (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (hm : Mixed L i j) (hs : ∀ u v, Mixed L u v → x i ≤ x u) :
    (∃ y, 0 ≤ y ∧ supply (reset d i j) (turn L i j (G.q i j)) y = y ∧ ∑ a, y a ≤ ∑ a, x a) ∨
    (∃ z, 0 ≤ z ∧ supply (reset d j i) (turn L j i (G.q j i)) z = z ∧ ∑ a, z a ≤ ∑ a, x a) := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have rev : Mixed L j i := ⟨hm.2,hm.1⟩
  have small := hs _ _ rev
  obtain ⟨p,r,hp,hr,⟨bj,cp⟩,⟨bi,cr⟩⟩ :=
    ration_prices (h.mixed i j hm) hm.1 hm.2 (h.row hx he i j) (h.row hx he j i)
  rw [← ext_eq he j i] at bj cp cr
  rw [← ext_eq he i j] at bi cr cp
  rw [G.symm i j] at cr
  let P := fun y z : I → ℝ => (∀ k, x k < x i → y k ≤ x k ∧ z k ≤ x k) ∧
    y j ≤ ext L x j i ∧ z i ≤ ext L x i j
  have cl : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2} := by
    unfold P
    simp only [Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun k => isClosed_iInter fun _ => ?_) ?_
    · exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    · exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
  have start : P 0 0 := by
    have nn (u v : I) : 0 ≤ ext L x u v := add_nonneg zero_le_one
      (sum_nonneg fun k _ => mul_nonneg (h.form.2 u k).cell.nn (hx k))
    exact ⟨fun k _ => ⟨hx k,hx k⟩,nn _ _,nn _ _⟩
  apply supply_bound (fun u v => ((turned h.form e).2 u v).cell)
    (fun u v => ((turned h.form e.symm).2 u v).cell)
    (reset_pos h i j) (reset_pos h j i) hp hr hx P cl start
  intro y z _ _ hP hb
  have sy (k) (hk : x k < x i) := (hP.1 k hk).1
  have sz (k) (hk : x k < x i) := (hP.1 k hk).2
  have ay := ext_turn (L := L) (d := d) e (G.q i j) y
  have az := ext_turn (L := L) (d := d) e.symm (G.q j i) z
  have ey := early_ext h hx he rev bj (min_eq_right small).symm sy
  have ez := early_ext h hx he hm bi (min_eq_left small).symm sz
  constructor
  · refine ⟨?_,ay.2.trans_le ey,az.2.trans_le ez⟩
    intro k hk
    have ki : k ≠ i := fun t => hk.ne (congrArg x t)
    have kj : k ≠ j := fun t => (hk.trans_le small).ne (congrArg x t)
    rw [untouched k ki kj, untouched k kj ki]
    exact ⟨early_step h hx he hs sy k hk,early_step h hx he hs sz k hk⟩
  · intro k
    by_cases ki : k = i
    · subst k
      rw [ay.1,az.2]
      have yi := early_ext h hx he hm bi (min_eq_left small).symm sy
      have w := mul_le_mul_of_nonneg_left hP.2.1 (mul_nonneg hp.le (Nat.cast_nonneg (G.q i j)))
      linarith [mul_le_mul_of_nonneg_left yi hp.le, mul_le_mul_of_nonneg_left ez hr.le]
    by_cases kj : k = j
    · subst k
      rw [ay.2,az.1]
      have zj := early_ext h hx he rev bj (min_eq_right small).symm sz
      have w := mul_le_mul_of_nonneg_left hP.2.2 (mul_nonneg hr.le (Nat.cast_nonneg (G.q j i)))
      linarith [mul_le_mul_of_nonneg_left ey hp.le, mul_le_mul_of_nonneg_left zj hr.le]
    rw [untouched k ki kj, untouched k kj ki]
    exact average h he hb k

#print axioms early_ext
#print axioms turned
#print axioms branch
end Replication.GraphMargin
