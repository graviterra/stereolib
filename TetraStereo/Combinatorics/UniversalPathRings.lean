import TetraStereo.Combinatorics.UniversalPathGluing
import TetraStereo.Combinatorics.UniversalPathReachCore

/-! # Arbitrary three-hop data on a symmetric bond graph

Use the union of the two closed stars of each bond. Include a redundant
single-star chart at each label, so isolated sites and leaves need no
exceptions. A transition needs to align only the shared center's star.
Other common labels agree as a consequence of loop closure. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
open HexagonStrip Reach

variable {I : Type} {E : I → I → Prop}

abbrev Charts (E : I → I → Prop) := {k : I × I // Star E k.1 k.2}

def self (E : I → I → Prop) (i : I) : Charts E := ⟨(i,i),.inl rfl⟩
def EndAt (a : Charts E) (i : I) := a.val.1 = i ∨ a.val.2 = i
def Member (a : Charts E) (i : I) := ∃ j, EndAt a j ∧ Star E j i
def Linked (a b : Charts E) := ∃ j, EndAt a j ∧ EndAt b j

theorem home (E : I → I → Prop) (i : I) : Member (self E i) i :=
  ⟨i,.inl rfl,.inl rfl⟩

theorem same_block (sym : ∀ x y, E x y → E y x)
    {a : Charts E} {i j : I} (l : Member a i) (r : Member a j) :
    Near E 3 i j := by
  obtain ⟨x,hx,u⟩ := l
  obtain ⟨y,hy,v⟩ := r
  refine near_three (star_sym sym u) ?_ v
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact .inl rfl
  · exact a.property
  · exact star_sym sym a.property
  exact .inl rfl

theorem near_iff (sym : ∀ x y, E x y → E y x) (i j : I) :
    Near E 3 i j ↔ ∃ a : Charts E, Member a i ∧ Member a j := by
  refine ⟨?_,fun ⟨_,h,k⟩ => same_block sym h k⟩
  rintro ⟨n,le,w,path,ends⟩
  suffices ∃ a : Charts E, Member a (w 0) ∧ Member a (w n) by
    obtain ⟨a,l,r⟩ := this
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a,l,r⟩
    exact ⟨a,r,l⟩
  interval_cases n
  · exact ⟨_,home E _,home E _⟩
  · exact ⟨_,home E _,w 0,.inl rfl,.inr (path 0 (by decide))⟩
  · exact ⟨self E (w 1),⟨_,.inl rfl,.inr (sym _ _ (path 0 (by decide)))⟩,
      _,.inl rfl,.inr (path 1 (by decide))⟩
  exact ⟨⟨(w 1,w 2),.inr (path 1 (by decide))⟩,
    ⟨_,.inl rfl,.inr (sym _ _ (path 0 (by decide)))⟩,_,.inr rfl,.inr (path 2 (by decide))⟩

variable {p : Charts E → I → V} {T : Charts E → Motion} {g : Charts E → Charts E → Motion}

def OnStars (p : Charts E → I → V) (g : Charts E → Charts E → Motion) :=
  ∀ a b j, EndAt a j → EndAt b j → ∀ i, Star E j i → g a b (p b i) = p a i

theorem star_assembly (align : OnStars p g) (pot : Integrates Linked g T) :
    Places Member p T (fun i => T (self E i) (p (self E i) i)) := by
  have alignAt (a b : Charts E) (j : I) (ha : EndAt a j) (hb : EndAt b j)
      (i : I) (hi : Star E j i) : T a (p a i) = T b (p b i) := by
    rw [pot a b ⟨j,ha,hb⟩,IsometryEquiv.mul_apply,align a b j ha hb i hi]
  rintro a i ⟨j,ha,h⟩
  let b : Charts E := ⟨(j,i),h⟩
  exact (alignAt a b j ha (.inl rfl) i h).trans
    (alignAt b (self E i) i (.inr rfl) (.inl rfl) i (.inl rfl))

theorem local_closure :
    (∃ q, Local Member p q) ↔ ∃ g, OnStars p g ∧ Balanced Linked g := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨T,ok⟩ := local_iff.mp h
    exact ⟨relative T,fun a b j ha hb i hi =>
      ok.aligns Linked a b ⟨j,ha,hb⟩ i ⟨j,ha,hi⟩ ⟨j,hb,hi⟩,
      closure_iff.mpr ⟨T,integrates_relative _ _⟩⟩
  rintro ⟨g,h,k⟩
  obtain ⟨T,pot⟩ := closure_iff.mp k
  exact ⟨_,local_iff.mpr ⟨T,star_assembly h pot⟩⟩

/-- The submitted local charts may come from unrelated coordinate frames.
The hypothesis checks each against the input squared lengths. -/
def Checked (p : Charts E → I → V) (D : I → I → ℝ) :=
  ∀ a i j, Member a i → Member a j → ‖p a i - p a j‖^2 = D i j

def Matches (E : I → I → Prop) (D : I → I → ℝ) (q : I → V) :=
  ∀ i j, Near E 3 i j → ‖q i - q j‖^2 = D i j

variable {D : I → I → ℝ}

theorem matches_iff (sym : ∀ x y, E x y → E y x) (ok : Checked p D) (q : I → V) :
    Matches E D q ↔ Local Member p q := by
  constructor
  · exact fun h a i j u v => (ok a i j u v).trans (h i j (same_block sym u v)).symm
  intro h i j close
  obtain ⟨a,u,v⟩ := (near_iff sym i j).mp close
  exact (h a i j u v).symm.trans (ok a i j u v)

theorem ring_iff (sym : ∀ x y, E x y → E y x) (ok : Checked p D) :
    (∃ q, Matches E D q) ↔ ∃ g, OnStars p g ∧ Balanced Linked g := by
  simp only [matches_iff sym ok,local_closure]

theorem ring_filter (sym : ∀ x y, E x y → E y x) (ok : Checked p D)
    (test : (I → V) → Prop) :
    (∃ q, Matches E D q ∧ test q) ↔ ∃ g T, OnStars p g ∧ Integrates Linked g T ∧
      test (fun i => T (self E i) (p (self E i) i)) := by
  constructor
  · rintro ⟨q,h,t⟩
    obtain ⟨T,v⟩ := local_iff.mp ((matches_iff sym ok q).mp h)
    refine ⟨relative T,T,fun a b j ha hb i hi =>
      v.aligns Linked a b ⟨j,ha,hb⟩ i ⟨j,ha,hi⟩ ⟨j,hb,hi⟩,integrates_relative _ _,?_⟩
    exact (show (fun i => T (self E i) (p (self E i) i)) = q from
      funext fun i => v _ _ (home E i)).symm ▸ t
  rintro ⟨g,T,h,k,t⟩
  exact ⟨_,(matches_iff sym ok _).mpr (local_iff.mpr ⟨T,star_assembly h k⟩),t⟩

assert_kernel_only near_iff
assert_kernel_only local_closure
assert_kernel_only ring_iff
assert_kernel_only ring_filter
end TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
