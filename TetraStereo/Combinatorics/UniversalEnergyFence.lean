import TetraStereo.Combinatorics.UniversalEnergyBoxes
import TetraStereo.Combinatorics.UniversalEnergyComponent
import TetraStereo.Combinatorics.UniversalEnergyLift

/-!
# Exact certificates for disconnection

The code sees rational endpoints and a list of rational boxes. The
universal check includes every surface of the sublevel and all the
hidden potential gates. The topological argument uses coordinates only.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set Quantified

variable {α : Type}

def Separates (K : Set (α → ℝ)) (x y : α → ℝ) (f : Fence α) :=
  left f x ∧ right f y ∧ ∀ z ∈ K, left f z ∨ right f z

theorem Separates.no_component {K : Set (α → ℝ)} {x y : α → ℝ} {f : Fence α}
    (h : Separates K x y f) (hx : x ∈ K) : y ∉ connectedComponentIn K x := by
  intro hy
  obtain ⟨z,_,l,r⟩ := isPreconnected_connectedComponentIn
    {t | left f t} {t | right f t} (open_left f) (open_right f)
    (fun t ht => h.2.2 t (connectedComponentIn_subset K x ht))
    ⟨x,mem_connectedComponentIn hx,h.1⟩ ⟨y,hy,h.2.1⟩
  exact exclusive f z l r

theorem fence_iff {K : Set (α → ℝ)} (hc : IsCompact K) {x y : α → ℝ}
    (hx : x ∈ K) (hy : y ∈ K) :
    (∃ f, Separates K x y f) ↔ y ∉ connectedComponentIn K x := by
  refine ⟨fun ⟨_,h⟩ => h.no_component hx,?_⟩
  intro hn
  obtain ⟨A,B,ha,hb,hd,hk,hxa,hyb⟩ := (split_iff hc hx hy).mp hn
  obtain ⟨f,hl,hr⟩ := exists_fence ha hb hd
  exact ⟨f,hl x hxa,hr y hyb,fun z hz => (show z ∈ A ∪ B from hk ▸ hz).imp (hl z) (hr z)⟩

def leftF (f : Fence α) : Formula α :=
  .any f fun b => .all b fun s =>
    .and (.lt (.rat s.lo) (.var s.i)) (.lt (.var s.i) (.rat s.hi))

def rightF (f : Fence α) : Formula α :=
  .all f fun b => .any b fun s =>
    .or (.lt (.var s.i) (.rat s.lo)) (.lt (.rat s.hi) (.var s.i))

theorem leftF_iff (f : Fence α) (x : α → ℝ) : (leftF f).Holds x ↔ left f x := by
  simp [leftF,left,inn,Slice.inside]

theorem rightF_iff (f : Fence α) (x : α → ℝ) : (rightF f).Holds x ↔ right f x := by
  simp [rightF,right,extn,Slice.outside]

def region (D : Formula α) (p : Potential α) : Set (α → ℝ) := {z | allowed D p z}

def below (D : Formula α) (p : Potential α) (a : ℝ) :=
  {z | z ∈ region D p ∧ p.val z ≤ a}

def realPoint (x : α → ℚ) : α → ℝ := fun i => ↑(x i)

variable (D : Formula α) (p : Potential α) (a : ℚ)

def levelF : Formula (α ⊕ p.Aux) :=
  .and ((D.rename Sum.inl).and p.finiteGraph) (.le p.finiteOutput (.rat a))

theorem level_forall (P : (α → ℝ) → Prop) :
    (∀ u, (levelF D p a).Holds u → P (u ∘ Sum.inl)) ↔
      ∀ z ∈ below D p a, P z := by
  constructor
  · intro h z hz
    obtain ⟨u,rfl,hu⟩ := extend D p z hz.1
    exact h u ⟨hu,(project D p u hu).2.ge.trans hz.2⟩
  intro h u hu
  obtain ⟨hd,he⟩ := project D p u hu.1
  exact h _ ⟨hd,he.le.trans hu.2⟩

variable [DecidableEq α] (xs : List α) (x y : α → ℚ) (f : Fence α)

def coverQuery : Quantified (α ⊕ p.Aux) :=
  allList (names p xs) (.atom ((levelF D p a).imp (((leftF f).or (rightF f)).rename Sum.inl)))

def verify : Bool :=
  (leftF f).check x && (rightF f).check y && (coverQuery D p a xs f).run

theorem verify_iff (full : ∀ i, i ∈ xs) :
    verify D p a xs x y f = true ↔ Separates (below D p a) (realPoint x) (realPoint y) f := by
  simp only [verify,Bool.and_eq_true,Formula.check_iff,leftF_iff,rightF_iff,coverQuery,
    Quantified.run_iff,holds_allList,names_full p xs full,not_true_eq_false,
    false_implies,implies_true,true_implies,Holds,Formula.holds_imp,Formula.holds_rename,
    Formula.Holds,Separates,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    level_forall D p a (fun z => left f z ∨ right f z)

omit [DecidableEq α] in
theorem compact_below (hc : IsCompact (region D p)) (d : ℝ) : IsCompact (below D p d) := by
  have he : ContinuousOn p.val (region D p) := p.continuousOn_val.mono fun _ h => h.2
  exact hc.of_isClosed_subset (hc.isClosed.isClosed_le he (continuousOn_const (c := d)))
    (fun _ h => h.1)

theorem certificate_iff (full : ∀ i, i ∈ xs) (hc : IsCompact (below D p a))
    (hx : realPoint x ∈ below D p a) (hy : realPoint y ∈ below D p a) :
    (∃ w, verify D p a xs x y w = true) ↔
      realPoint y ∉ connectedComponentIn (below D p a) (realPoint x) := by
  simp_rw [verify_iff D p a xs x y _ full]
  exact fence_iff hc hx hy

assert_kernel_only fence_iff
assert_kernel_only verify_iff
assert_kernel_only certificate_iff
end TetraStereo.Combinatorics.Universal.Energy
