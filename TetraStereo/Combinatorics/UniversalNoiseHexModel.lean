import TetraStereo.Combinatorics.UniversalNoiseHexRadius
import TetraStereo.Combinatorics.UniversalNoiseReport

/-! # Compile the spatial model with three squared diagonals and a zero point

The exact image theorem eliminates all eighteen spatial coordinates before
the generic compiler sees the problem. No square roots enter the syntax.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonCage.Runtime Work Cell Energy.Scale Set
abbrev Latent := Fin 3 ⊕ Unit

def centralF (q a b c : Expr Latent) : Formula Latent :=
  .and (.eq a (q+1)) (.and (.eq b (q+1)) (.eq c (q+1)))

def imageF (q a b c : Expr Latent) : Formula Latent :=
  let x := 2*(q+1)-b-c
  let y := 2*(q+1)-c-a
  let z := 2*(q+1)-a-b
  let u := q-1
  let g := a*b*c-u*u*(a+b+c)-2*(u*u*u)
  let line := Formula.eq (2*(x*y+y*z+z*x)) (x*x+y*y+z*z)
  let det := Formula.and (.eq g 0) line
  let area := Formula.and (.le 0 x) (.and (.le 0 y) (.and (.le 0 z) det))
  let pos := Formula.and (.lt 0 a) (.and (.lt 0 b) (.and (.lt 0 c) area))
  .and (.le q 3) (.or (centralF q a b c) pos)

theorem imageF_iff (q a b c : Expr Latent) (x : Latent → ℝ) :
    (imageF q a b c).Holds x ↔ Feasible (q.eval x) (a.eval x) (b.eval x) (c.eval x) := by
  simp [imageF,centralF,Feasible,pow_succ]

def sensor : Sensor Latent (Fin 3) :=
  ⟨fun i => Expr.var (.inl i) + Expr.var (.inr ()),fun _ => 1⟩

def model (q : ℚ) (shift yes : Bool) : Formula Latent :=
  let chord (i : Fin 3) := Expr.var (α:=Latent) (.inl i)
  let f := centralF (.rat q) (chord 0) (chord 1) (chord 2)
  let ok := imageF (.rat q) (chord 0) (chord 1) (chord 2)
  .and (if yes then f else .and f.not ok)
    (if shift then .top else .eq (.var (.inr ())) 0)

variable {q : ℚ} (lo : 1 < (q:ℝ)) (shift yes : Bool)

theorem centralF_iff (x : Latent → ℝ) :
    (centralF (.rat q) (.var (.inl 0)) (.var (.inl 1)) (.var (.inl 2))).Holds x ↔
      (fun i => x (.inl i)) = center q := by
  simp [centralF]
  constructor
  · rintro ⟨u,v,w⟩
    funext i
    fin_cases i
    · exact u
    · exact v
    exact w
  intro e
  exact ⟨congrFun e 0,congrFun e 1,congrFun e 2⟩

include lo
theorem model_iff (x : Latent → ℝ) :
    (model q shift yes).Holds x ↔
      (if yes then (fun i => x (.inl i)) = center q else (fun i => x (.inl i)) ∈ flexible q)
        ∧ (shift = false → x (.inr ()) = 0) := by
  cases yes <;> cases shift <;>
    simp [model,centralF_iff,imageF_iff,flexible,← feasible_iff lo]

theorem model_image : Noise.image sensor (model q shift yes) = family q shift yes := by
  ext z
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨h1,h2⟩ := (model_iff lo shift yes x).mp h
    exact ⟨_,h1,_,h2,rfl⟩
  rintro ⟨v,h,b,hb,rfl⟩
  exact ⟨Sum.elim v (fun _ => b),(model_iff lo shift yes _).mpr ⟨h,hb⟩,rfl⟩

variable (hi : (q:ℝ) < 3) (t : ℕ)
include hi
noncomputable def endpoint (u : ℝ) (shift : Bool) (t : ℕ) :=
  if t = 0 then critical u shift else 0

theorem bad_ray :
    {r | common sensor t (model q shift true) (model q shift false) r} =
      Ici (endpoint q shift t) := by
  ext r
  have tol_eq : tol sensor r = fun _ => r := by funext i; simp [tol,sensor]
  simp only [mem_setOf,common_iff,model_image lo,tol_eq,mem_Ici]
  change 0 ≤ r ∧ collision q r t shift ↔ _
  by_cases hr : 0 ≤ r
  · rw [collision_iff lo hi shift hr]
    cases t <;> simp [endpoint,hr]
  have low := (critical_pos lo hi shift).le
  exact iff_of_false (fun h => hr h.1) (fun h => hr
    (le_trans (by unfold endpoint; split <;> simp [low]) h))

assert_kernel_only imageF_iff
assert_kernel_only centralF_iff
assert_kernel_only model_iff
assert_kernel_only model_image
assert_kernel_only bad_ray
omit lo hi in
theorem code_Ici {k : ℝ} {tag : Threshold} {c : RootCode}
    (h : Choice.Rate.Answer (Ici k) tag c) : tag = .attained ∧ Represents c k := by
  cases tag with
  | unreachable =>
    change Ici k = ∅ at h
    exact (nonempty_Ici.ne_empty h).elim
  | attained =>
    obtain ⟨u,g,e⟩ := h
    exact ⟨rfl,Set.Ici_injective e ▸ g⟩
  | unattained =>
    obtain ⟨u,_,e⟩ := h
    have m : u < k := (Set.ext_iff.mp e k).mp (mem_Ici.mpr (le_refl k))
    obtain ⟨v,hv,hk⟩ := exists_between m
    exact (hk.not_ge ((Set.ext_iff.mp e v).mpr (mem_Ioi.mpr hv))).elim

def axes : List Latent := [.inl 0,.inl 1,.inl 2,.inr ()]
def channels : List (Fin 3) := [0,1,2]

omit lo hi in
theorem compiled_Ici {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype ι]
    (p : Sensor α ι) (a b : Formula α) (xs : List α) (is : List ι)
    (full : ∀ i, i ∈ xs) (all : ∀ i, i ∈ is) (nd : is.Nodup) (k : ℝ)
    (e : {r | common p t a b r} = Ici k) :
    let m := compileM p t a b xs is
    m.out.2.1 = .attained ∧ Represents m.out.2.2 k ∧
    m.steps = compileCost p t a b xs is := by
  have h := threshold_spec p t a b xs is full all nd
  rw [e] at h
  have f := code_Ici h
  simp only [compileM_out,compileM_steps]
  exact ⟨f.1,f.2,True.intro⟩

assert_kernel_only compiled_Ici

theorem compiled_radius :
    let m := compileM sensor t (model q shift true) (model q shift false) axes channels
    m.out.2.1 = .attained ∧ Represents m.out.2.2 (endpoint q shift t) ∧
    m.steps = compileCost sensor t (model q shift true) (model q shift false) axes channels := by
  have full : ∀ i, i ∈ axes := by
    intro a
    cases a with
    | inl i => fin_cases i <;> simp [axes]
    | inr u => cases u; simp [axes]
  have all : ∀ i, i ∈ channels := by intro i; fin_cases i <;> decide
  exact compiled_Ici t sensor (model q shift true) (model q shift false)
    axes channels full all (by decide) (endpoint q shift t) (bad_ray lo shift hi t)

assert_kernel_only code_Ici
assert_kernel_only compiled_radius
end TetraStereo.Combinatorics.Universal.Noise.Hex
