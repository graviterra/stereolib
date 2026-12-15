import TetraStereo.Combinatorics.UniversalNoiseLayers
import TetraStereo.Combinatorics.UniversalOrbitTensorRank

/-! # The exact price of a shared error budget across a cut

One clean interface state can require t+1 live continuation messages.
The extra index records how much of the joint budget has been used.
No assumption on the internal cardinality of a block is needed.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Layers
open Choice.Orbit.Cut Set
variable {S X Y : Type} {t : ℕ} (L : Layers S X t) (R : Layers S Y t)


abbrev Index (S : Type) (t : ℕ) := S × Fin (t+1)

def joint (x : X) (y : Y) := ∃ s, L.cost s x + R.cost s y ≤ t

def left (i : Index S t) := {x | L.cost i.1 x = i.2.val}
def right (i : Index S t) := {y | i.2.val + R.cost i.1 y ≤ t}

theorem cover (x : X) (y : Y) :
    joint L R x y ↔ ∃ i : Index S t, x ∈ left L i ∧ y ∈ right R i := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨(s,⟨L.cost s x,by omega⟩),rfl,h⟩
  rintro ⟨i,h,g⟩
  refine ⟨i.1,?_⟩
  rw [show L.cost i.1 x = i.2.val from h]
  exact g

theorem row_eq {x : X} {i : Index S t} (h : x ∈ left L i) :
    {y | joint L R x y} = right R i := by
  have hx : L.cost i.1 x = i.2.val := h
  ext y
  constructor
  · rintro ⟨s,hs⟩
    have eq := L.unique (s:=s) (r:=i.1) (x:=x) (by omega) (by omega)
    subst s
    rwa [hx] at hs
  exact fun g => (cover L R x y).mpr ⟨_,h,g⟩

theorem triangular :
    ∃ u : Index S t → X, ∃ v : Index S t → Y,
      ∀ i j, joint L R (u i) (v j) ↔ i.1 = j.1 ∧ i.2.val ≤ j.2.val := by
  choose u hu using fun i : Index S t => L.hit i.1 i.2
  choose v hv using fun j : Index S t => R.hit j.1 ⟨t-j.2.val,by omega⟩
  refine ⟨u,v,fun i j => ?_⟩
  have g : R.cost j.1 (v j) = t-j.2.val := hv j
  have f : L.cost i.1 (u i) = i.2.val := hu i
  constructor
  · rintro ⟨s,h⟩
    have a := L.unique (s:=s) (r:=i.1) (x:=u i) (by omega) (by omega)
    have b := R.unique (s:=s) (r:=j.1) (x:=v j) (by omega) (by omega)
    rw [a] at h
    rw [← b,a] at g
    exact ⟨a.symm.trans b,by omega⟩
  rintro ⟨e,le⟩
  refine ⟨i.1,?_⟩
  rw [f,e,g]
  omega

theorem optimal_cover {T : Type} (A : T → Set X) (B : T → Set Y)
    (ok : ∀ x y, joint L R x y ↔ ∃ s, x ∈ A s ∧ y ∈ B s) :
    Nonempty (Index S t ↪ T) := by
  obtain ⟨u,v,h⟩ := triangular L R
  choose f hf using fun i => (ok _ _).mp ((h i i).mpr ⟨rfl,le_rfl⟩)
  refine ⟨⟨f,?_⟩⟩
  intro i j eq
  have a := (h i j).mp ((ok _ _).mpr ⟨f i,(hf i).1,eq.symm ▸ (hf j).2⟩)
  have b := (h j i).mp ((ok _ _).mpr ⟨f j,(hf j).1,eq ▸ (hf i).2⟩)
  exact Prod.ext a.1 (Fin.ext (le_antisymm a.2 b.2))

theorem live_equiv : Nonempty (↥(support (joint L R)) ≃ Index S t) := by
  have eq : ∀ s : support (joint L R), ∃ i, s.val = right R i := by
    rintro ⟨s,⟨⟨y,hy⟩,x,rfl⟩⟩
    obtain ⟨i,h,_⟩ := (cover L R x y).mp hy
    exact ⟨i,row_eq L R h⟩
  choose f hf using eq
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro a b h
    exact Subtype.ext ((hf a).trans (h ▸ (hf b).symm))
  intro i
  obtain ⟨x,hx⟩ := L.hit i.1 i.2
  obtain ⟨y,hy⟩ := R.hit i.1 0
  have ok : joint L R x y := ⟨i.1,by rw [hx,hy]; simp; omega⟩
  let s : support (joint L R) := ⟨_,⟨y,ok⟩,x,rfl⟩
  have inj : Function.Injective (right R) := by
    intro a b e
    have bound (i j : Index S t) (he : right R i = right R j) :
        i.1 = j.1 ∧ i.2.val ≤ j.2.val := by
      obtain ⟨z,hz⟩ := R.hit j.1 ⟨t-j.2.val,by omega⟩
      change R.cost j.1 z = t-j.2.val at hz
      have hj : z ∈ right R j := by change j.2.val + R.cost j.1 z ≤ t; omega
      rw [← he] at hj
      change i.2.val + R.cost i.1 z ≤ t at hj
      have same := R.unique (s:=i.1) (r:=j.1) (x:=z) (by omega) (by omega)
      rw [same] at hj
      exact ⟨same,by omega⟩
    exact Prod.ext (bound a b e).1 (Fin.ext (le_antisymm (bound a b e).2 (bound b a e.symm).2))
  exact ⟨s,inj ((hf s).symm.trans (row_eq L R (i:=i) hx))⟩

theorem memory [Fintype S] :
    Nat.card ↥(support (joint L R)) = Fintype.card S * (t+1) := by
  obtain ⟨e⟩ := live_equiv L R
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin]

assert_kernel_only cover
assert_kernel_only row_eq
assert_kernel_only triangular
assert_kernel_only optimal_cover
assert_kernel_only live_equiv
assert_kernel_only memory
end TetraStereo.Combinatorics.Universal.Noise.Layers
