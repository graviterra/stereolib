import TetraStereo.Combinatorics.UniversalPathTranscriptLift

/-!
# Registration over a planar parabola

The seed triangle is measured. Each successive site sees some earlier
three planar sites. The triple may change at every step. This suffices
to force both projected coordinates and the magnitude of each height.
No nondegeneracy or even injectivity of a competing placement is assumed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Transcript
open HexagonStrip Atlas.Height
noncomputable section
open Classical

variable {I : Type} {S : Set I} {E : I → I → Prop} {x : I → ℝ}

structure Plan (S : Set I) (E : I → I → Prop) where
  a : I
  b : I
  c : I
  flat : ∀ i ∈ [a,b,c], i ∉ S
  seed : ∀ i ∈ [a,b,c], ∀ j ∈ [a,b,c], E i j
  rank : I → ℕ
  step : ∀ i, i ∉ [a,b,c] → ∃ u v w,
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
    ∀ j ∈ [u,v,w], j ∉ S ∧ rank j < rank i ∧ E j i

private theorem align (P : Plan S E) (p q : I → V)
    (agree : ∀ i j, E i j → table p i j = table q i j) :
    ∃ r : I → V, table r = table q ∧ ∀ i ∈ [P.a,P.b,P.c], r i = p i := by
  let J := {i : I // i ∈ [P.a,P.b,P.c]}
  have dist (i j : J) : ‖q i.val-q j.val‖^2 = ‖p i.val-p j.val‖^2 :=
    (agree _ _ (P.seed _ i.property _ j.property)).symm
  rcases Atlas.proper_or_neg (p := fun i : J => q i.val) (q := fun i => p i.val) dist with
    ⟨R,t,_,e⟩ | ⟨R,t,_,e⟩
  · refine ⟨fun i => R (q i) + t,?_,fun i hi => e ⟨i,hi⟩⟩
    funext i j
    simp only [table,add_sub_add_right_eq_sub,← map_sub,R.norm_map]
  refine ⟨fun i => -(R (q i) + t),?_,?_⟩
  · funext i j
    simp only [table,← neg_sub',norm_neg,add_sub_add_right_eq_sub,← map_sub,R.norm_map]
  intro i hi
  exact neg_eq_iff_eq_neg.mpr (e ⟨i,hi⟩)

private theorem line {a b : ℝ} (ab : a ≠ b) (p q : V)
    (ha : ‖!₂[a,a^2,0]-p‖^2 = ‖!₂[a,a^2,0]-q‖^2)
    (hb : ‖!₂[b,b^2,0]-p‖^2 = ‖!₂[b,b^2,0]-q‖^2) :
    p 0 - q 0 + (a+b)*(p 1-q 1) = 0 := by
  rw [xyz,xyz] at ha hb
  simp [Matrix.cons_val_two] at ha hb
  apply mul_left_cancel₀ (sub_ne_zero.mpr ab)
  linear_combination (hb-ha)/2

theorem projection (hx : Function.Injective x) (p q : I → V) {i u v w : I}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (pin : ∀ j ∈ [u,v,w], p j = !₂[x j,(x j)^2,0] ∧ table p j i = table q j i ∧ q j = p j) :
    p i 0 = q i 0 ∧ p i 1 = q i 1 ∧ (p i 2)^2 = (q i 2)^2 := by
  have eq (j) (hj : j ∈ [u,v,w]) :
      ‖!₂[x j,(x j)^2,0]-p i‖^2 = ‖!₂[x j,(x j)^2,0]-q i‖^2 := by
    obtain ⟨r,h,s⟩ := pin j hj
    unfold table at h
    rwa [s,r] at h
  have hu := eq u (by simp)
  have f := line (hx.ne uv) _ _ hu (eq v (by simp))
  have g := line (hx.ne uw) _ _ hu (eq w (by simp))
  have y : p i 1 = q i 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hx.ne vw))
    linear_combination f - g
  rw [y,sub_self,mul_zero,add_zero,sub_eq_zero] at f
  refine ⟨f,y,?_⟩
  rw [xyz,xyz,f,y,add_right_inj] at hu
  simpa [Matrix.cons_val_two] using hu

def Fits (x : I → ℝ) (S : Set I) (E : I → I → Prop) : Set (I → I → ℝ) :=
  {T | ∃ q : I → V, table q = T ∧ ∀ i j, E i j → reading x S (fun _ => false) i j = T i j}

theorem representation (hx : Function.Injective x) (P : Plan S E) (silent : Independent S E) :
    Fits x S E = Set.range (reading x S) := by
  ext T
  constructor
  · rintro ⟨q,rfl,agree⟩
    let p := point x (height S (fun _ => false))
    obtain ⟨r,tab,fixed⟩ := align P p q agree
    have loc (i : I) : p i 0 = r i 0 ∧ p i 1 = r i 1 ∧ (p i 2)^2 = (r i 2)^2 := by
      induction i using (measure P.rank).wf.induction with
      | h i ih =>
        by_cases seed : i ∈ [P.a,P.b,P.c]
        · rw [fixed _ seed]
          exact ⟨rfl,rfl,rfl⟩
        obtain ⟨u,v,w,uv,uw,vw,links⟩ := P.step i seed
        apply projection hx p r uv uw vw
        intro j hj
        obtain ⟨flat,lt,link⟩ := links j hj
        have base : p j = !₂[x j,(x j)^2,0] := by simp [p,point,height,flat]
        refine ⟨base,by rw [tab]; exact agree j i link,?_⟩
        obtain ⟨a,b,c⟩ := ih j lt
        have d : p j 2 = 0 := by rw [base]; rfl
        have z : r j 2 = 0 := sq_eq_zero_iff.mp (by rw [← c,d]; norm_num)
        ext k
        fin_cases k
        · exact a.symm
        · exact b.symm
        exact z.trans d.symm
    let b (i : S) := decide (r i.val 2 = -1)
    have pose : point x (height S b) = r := by
      funext i
      obtain ⟨u,v,w⟩ := loc i
      ext k
      fin_cases k
      · exact u
      · exact v
      change height S b i = r i 2
      change (height S (fun _ => false) i)^2 = (r i 2)^2 at w
      by_cases hi : i ∈ S
      · simp [height,hi,b] at w ⊢
        rcases sq_eq_one_iff.mp w.symm with h|h <;> norm_num [h]
      simp [height,hi] at w ⊢
      exact (sq_eq_zero_iff.mp w.symm).symm
    exact ⟨b,by rw [reading,pose,tab]⟩
  rintro ⟨b,rfl⟩
  exact ⟨_,rfl,invisible x S silent _ b⟩

assert_kernel_only projection
assert_kernel_only representation
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Transcript
