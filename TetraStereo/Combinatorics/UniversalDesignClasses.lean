import TetraStereo.Combinatorics.UniversalDesignPaths
import TetraStereo.Combinatorics.UniversalDesignTable

/-!
# The finest distinction any sensor decoder can make

Connect two labels when some report is consistent with both, even if
different channels failed under the two explanations. A statistic is
recoverable exactly when constant on each connected component. The
algorithm outputs a polynomial test in the radius for each merger.
-/
namespace TetraStereo.Combinatorics.Universal.Design
open Cell Noise
variable {A P ι Y : Type}

def DecodesAll (R : A → (ι → ℝ) → Prop) (q : A → Y) :=
  ∃ d : (ι → ℝ) → Option Y, ∀ a z, R a z → d z = some (q a)

def touches (R : A → (ι → ℝ) → Prop) (a b : A) :=
  a = b ∨ ∃ z, R a z ∧ R b z

theorem invariant (R : A → (ι → ℝ) → Prop) (q : A → Y) (ks : List A) :
    DecodesAll R q ↔ ∀ a b, via (touches R) ks a b → q a = q b := by
  classical
  constructor
  · rintro ⟨d,hd⟩ a b
    apply via_constant q _ ks
    rintro i j (rfl|⟨z,x,y⟩)
    · rfl
    exact Option.some.inj ((hd i z x).symm.trans (hd j z y))
  intro h
  refine ⟨fun z => if hz : ∃ a, R a z then some (q hz.choose) else none,?_⟩
  intro a z ha
  have hz : ∃ i, R i z := ⟨_,ha⟩
  simp only [dif_pos hz]
  exact congrArg some (h _ _ (via_edge _ (Or.inr ⟨z,hz.choose_spec,ha⟩)))

def component (R : A → (ι → ℝ) → Prop) (ks : List A) (a : A) :=
  {b | via (touches R) ks a b}

theorem component_eq (R : A → (ι → ℝ) → Prop) (ks : List A) (full : ∀ i, i ∈ ks)
    (a b : A) : component R ks a = component R ks b ↔ via (touches R) ks a b := by
  constructor
  · intro e
    have h : b ∈ component R ks b := via_edge _ (Or.inl rfl)
    rw [← e] at h
    exact h
  intro ab
  have ba := via_symm (E:=touches R) (fun i j h => by
    rcases h with rfl|⟨z,x,y⟩
    · exact Or.inl rfl
    exact Or.inr ⟨z,y,x⟩) ks ab
  exact Set.ext fun _ => ⟨via_join (full a) ba,via_join (full b) ab⟩

theorem finest (R : A → (ι → ℝ) → Prop) (ks : List A) (full : ∀ i, i ∈ ks) :
    DecodesAll R (component R ks) ∧
    ∀ q : A → Y, DecodesAll R q ↔
      ∀ a b, component R ks a = component R ks b → q a = q b := by
  simp only [component_eq R ks full]
  exact ⟨(invariant ..).mpr (fun a b h => (component_eq R ks full a b).mpr h),
    fun q => invariant R q ks⟩

variable [DecidableEq P] [DecidableEq ι] [DecidableEq A]
  (models : A → Formula P) (sensor : Sensor P ι) (t : ℕ)
  (ps : List P) (is : List ι) (ks : List A)

def edge (a b : A) : Formula Unit :=
  if a = b then .le 0 (.var ())
  else unsafeF sensor t (models a) (models b) ps is

def merger := paths (edge models sensor t ps is) ks

variable [Fintype ι] {ps is} (hp : ∀ i, i ∈ ps) (hi : ∀ j, j ∈ is) (nd : is.Nodup)

omit [DecidableEq P] [DecidableEq ι] [DecidableEq A] in
def reports (r : ℝ) (a : A) := Explains sensor t (models a) r

include hp hi nd

theorem edge_iff (r : ℝ) (a b : A) :
    r ∈ ray (edge models sensor t ps is a b) ↔
      0 ≤ r ∧ touches (reports models sensor t r) a b := by
  unfold edge
  split
  · rename_i e
    simp [ray,Formula.Holds,Expr.eval,touches,e]
  · rename_i h
    rw [unsafeF_iff _ _ _ _ _ _ hp hi nd]
    simp only [touches,h,false_or,common,reports]

theorem component_iff {r : ℝ} (hr : 0 ≤ r) (a b : A) :
    r ∈ ray (merger models sensor t ps is ks a b) ↔
      b ∈ component (reports models sensor t r) ks a := by
  rw [merger,paths_iff]
  have e : (fun i j => r ∈ ray (edge models sensor t ps is i j)) =
      touches (reports models sensor t r) := by
    funext i j
    exact propext ((edge_iff models sensor t hp hi nd r i j).trans (and_iff_right hr))
  rw [e]
  rfl

theorem sharp_merger (a b : A) :
    let g := merger models sensor t ps is ks a b
    Choice.Rate.Answer (ray g) (classify g) (rootCode g) := by
  apply threshold_of
  · apply paths_up
    intro i j r s le
    rw [edge_iff models sensor t hp hi nd,edge_iff models sensor t hp hi nd]
    rintro ⟨hr,h|⟨z,x,y⟩⟩
    · exact ⟨hr.trans le,Or.inl h⟩
    have h := common_mono sensor t (models i) (models j) le ⟨hr,z,x,y⟩
    exact ⟨h.1,Or.inr h.2⟩
  · apply paths_bottom
    exact fun i j r h => ((edge_iff models sensor t hp hi nd r i j).mp h).1

theorem decodes_iff_mergers (q : A → Y) {r : ℝ} (hr : 0 ≤ r) :
    DecodesAll (reports models sensor t r) q ↔
      ∀ a b, r ∈ ray (merger models sensor t ps is ks a b) → q a = q b := by
  simp only [component_iff models sensor t ks hp hi nd hr]
  exact invariant _ q ks

assert_kernel_only invariant
assert_kernel_only component_eq
assert_kernel_only finest
assert_kernel_only component_iff
assert_kernel_only sharp_merger
assert_kernel_only decodes_iff_mergers
end TetraStereo.Combinatorics.Universal.Design
