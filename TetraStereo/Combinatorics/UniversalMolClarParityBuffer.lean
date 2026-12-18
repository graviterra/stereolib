import TetraStereo.Combinatorics.UniversalMolClarParityMesh

/-! # Uniform separation from the forbidden ray

The usable region allows just one lower face, the one on which
a reflection pairs the facets. A compactness argument separates
the other faces from the ray opposite the first color direction.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric
open scoped Classical
noncomputable section
variable {ι : Type*} {a b y z : Space ι} {h j : ι} {F : Space ι → Space ι}

def Safe (a b : Space ι) (h : ι) (z : Space ι) :=
  (∀ i, z i < b i) ∧ ∀ i, i ≠ h → a i < z i

def Ray (j : ι) (z : Space ι) := z j ≤ 0 ∧ ∀ i, i ≠ j → z i = 0

def foot (j : ι) (z : Space ι) : Space ι := fun i => if i = j then max 0 (z i) else z i

theorem foot_zero : foot j z = 0 ↔ Ray j z := by
  constructor
  · intro k
    exact ⟨max_eq_left_iff.mp (by simpa only [foot,if_pos rfl,Pi.zero_apply] using congrFun k j),
      fun i m => by simpa only [foot,if_neg m,Pi.zero_apply] using congrFun k i⟩
  intro k
  funext i
  by_cases m : i = j
  · subst i;simp only [foot,Pi.zero_apply];exact max_eq_left k.1
  simpa only [foot,if_neg m,Pi.zero_apply] using k.2 i m

theorem foot_continuous (j : ι) : Continuous (foot j) := by
  apply continuous_pi
  intro i
  by_cases m : i = j
  · simp only [foot,if_pos m]
    exact continuous_const.max (continuous_apply _)
  simp only [foot,if_neg m]
  exact continuous_apply _

variable [Fintype ι]

theorem safe_open (a b : Space ι) (h : ι) : IsOpen {z | Safe a b h z} := by
  have top : IsOpen (⋂ i, {z : Space ι | z i < b i}) :=
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply _) continuous_const
  have bottom : IsOpen (⋂ i ∈ (univ : Finset ι).erase h, {z : Space ι | a i < z i}) :=
    isOpen_biInter_finset fun _ _ => isOpen_lt continuous_const (continuous_apply _)
  have eq : {z | Safe a b h z} = (⋂ i, {z : Space ι | z i < b i}) ∩
      (⋂ i ∈ (univ : Finset ι).erase h, {z : Space ι | a i < z i}) := by
    ext z
    simp [Safe]
  rw [eq]
  exact top.inter bottom

theorem buffer {U : Set (Space ι)} (o : IsOpen U) (c : Continuous F)
    (avoid : ∀ z ∈ Set.Icc a b, F z = 0 → z ∈ U) :
    ∃ ε > 0, ∀ z ∈ Set.Icc a b, ‖F z‖ < ε → z ∈ U := by
  let T := Set.Icc a b ∩ Uᶜ
  have closed : IsCompact T := isCompact_Icc.inter_right o.isClosed_compl
  by_cases e : T.Nonempty
  · obtain ⟨p,m,k⟩ := closed.exists_isMinOn e c.norm.continuousOn
    refine ⟨‖F p‖,norm_pos_iff.mpr (fun t => m.2 (avoid p m.1 t)),?_⟩
    intro z hz w
    exact by_contra fun n => w.not_ge (k (show z ∈ T from ⟨hz,n⟩))
  exact ⟨1,zero_lt_one,fun z hz _ => by_contra fun n => e ⟨z,hz,n⟩⟩

structure Mesh (a b : Space ι) (F : Space ι → Space ι) (N : ℕ) (δ ε : ℝ) : Prop where
  order : a ≤ b
  positive : 0 < N
  narrow : ∀ i, width a b N i < δ
  radius : 0 < δ
  error : 0 < ε
  uniform : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, dist x y < δ → dist (F x) (F y) < ε

theorem parameters (inside : Between a b y) (c : Continuous F)
    (unique : ∀ z ∈ Set.Icc a b, F z = 0 → z = y)
    (away : ∀ z ∈ Set.Icc a b, Ray j (F z) → Safe a b h z) {r : ℝ} (p : 0 < r) :
    ∃ (n : ℕ) (δ ε : ℝ), Mesh a b F (2*n) δ ε ∧ δ < r / 2 ∧
      (∀ z ∈ Set.Icc a b, ‖F z‖ < ε → dist z y < r / 2) ∧
      ∀ z ∈ Set.Icc a b, ‖foot j (F z)‖ < ε → Safe a b h z := by
  obtain ⟨u,hu,near⟩ := buffer (F := F) (U := ball y (r/2)) isOpen_ball c
    (a := a) (b := b) fun z m k => (unique z m k).symm ▸ mem_ball_self (by linarith : 0 < r/2)
  obtain ⟨v,hv,side⟩ := buffer (safe_open a b h) ((foot_continuous j).comp c)
    (a := a) (b := b) fun z m k => away z m (foot_zero.mp k)
  have e := lt_min hu hv
  have cont := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous c.continuousOn
  obtain ⟨d,hd,w⟩ := Metric.uniformContinuousOn_iff.mp cont _ e
  let δ := min d (r/4)
  have small : 0 < δ := lt_min hd (by linarith)
  obtain ⟨n,pos,bnd⟩ := fine a b small
  refine ⟨n,δ,_,⟨fun i => ((inside i).1.trans (inside i).2).le,pos,bnd,small,e,
    fun x hx z hz k => w x hx z hz (k.trans_le (min_le_left ..))⟩,?_,?_,?_⟩
  · exact lt_of_le_of_lt (min_le_right ..) (by linarith)
  · exact fun z m k => mem_ball.mp (near z m (k.trans_le (min_le_left ..)))
  exact fun z m k => side z m (k.trans_le (min_le_right ..))

assert_kernel_only parameters
end
end TetraStereo.Clar.Parity
