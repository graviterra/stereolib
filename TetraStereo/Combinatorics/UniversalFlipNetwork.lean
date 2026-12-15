import TetraStereo.Combinatorics.UniversalFlipAssemble

/-!
# A component criterion on arbitrary finite trees of tetrahedra

The distance domain may couple different cells. It need only contain
every pose realizing an interpolated set of local squared distances.
A separate globally extendable flat state for each reversing cell is
necessary and sufficient. The criterion requires no single common
flat witness. Some domains nevertheless force simultaneous flattening.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Tree

open HexagonStrip Set
open scoped unitInterval
noncomputable section

variable {A : Type} {B : List (Block A)} {R : Set (State A)} {p q : State A}

def Along (B : List (Block A)) (R : Set (State A)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, ∀ t : I, ∀ z : State A,
    (∀ e ∈ B, read z e = blend (read p e) (read q e) t) → z ∈ R

theorem Along.remark (conv : Along B R) (tree : Built B)
    (safe : ∀ z ∈ R, Regular B z) : Remarkable R B volume := by
  classical
  intro w hw b
  choose r hr using (fun e => marked_pose (w ∘ e) (b e))
  have data (e) (_ : e ∈ B) : lengths (r e) = read w e := (hr e).1
  have good (e) (h : e ∈ B.dropLast) : 0 < area (r e) :=
    area_of_eq (hr e).1.symm (safe _ hw e h)
  obtain ⟨z,hz⟩ := tree.assemble _ (physical B w) r data good
  have inside : z ∈ R := conv w hw w hw 0 z fun e he => by
    rw [(hz e he).1,show ((0 : I) : ℝ) = 0 by rfl,blend_zero]
  refine ⟨z,inside,?_⟩
  intro e he
  rw [(hz e he).2]
  refine ⟨(hr e).2,fun h => ?_⟩
  change orient (w ∘ e) = 0 at h
  exact sq_eq_zero_iff.mp ((orient_sq (hr e).1).trans (sq_eq_zero_iff.mpr h))

theorem must_zero (motion : JoinedIn R p q) (e : Block A)
    (opp : volume p e * volume q e < 0) :
    ∃ w ∈ R, volume w e = 0 := by
  obtain ⟨γ,hγ⟩ := motion
  have s : p ∈ range γ := ⟨0,γ.source⟩
  have t : q ∈ range γ := ⟨1,γ.target⟩
  have cont : Continuous (fun z : State A => volume z e) :=
    continuous_orient.comp (show Continuous (fun z : State A => z ∘ e) from
      continuous_pi fun i => continuous_apply (e i))
  rcases mul_neg_iff.mp opp with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨_,⟨u,rfl⟩,eq⟩ := (isPreconnected_range γ.continuous).intermediate_value t s
      cont.continuousOn (show (0:ℝ) ∈ Icc (volume q e) (volume p e) from ⟨b.le,a.le⟩)
    exact ⟨_,hγ u,eq⟩
  obtain ⟨_,⟨u,rfl⟩,eq⟩ := (isPreconnected_range γ.continuous).intermediate_value s t
    cont.continuousOn (show (0:ℝ) ∈ Icc (volume p e) (volume q e) from ⟨a.le,b.le⟩)
  exact ⟨_,hγ u,eq⟩

theorem network (tree : Built B) (conv : Along B R) (safe : ∀ z ∈ R, Regular B z)
    (hp : p ∈ R) (hq : q ∈ R) :
    JoinedIn R p q ↔ ∀ e ∈ B, volume p e * volume q e < 0 → ∃ w ∈ R, volume w e = 0 := by
  refine ⟨fun path e _ => must_zero path e,?_⟩
  apply schedule (B := B) _ (conv.remark tree safe) hp hq
  intro x hx y hy same
  obtain ⟨γ,hγ⟩ := tree.lift x y (safe _ hx) (safe _ hy) same
  exact ⟨γ,fun t => conv x hx y hy t _ (hγ t)⟩

theorem Along.regular (conv : Along B R) : Along B {z | z ∈ R ∧ Regular B z} := by
  rintro x ⟨hx,rx⟩ y ⟨hy,ry⟩ t z h
  refine ⟨conv x hx y hy t z h,fun e he => ?_⟩
  exact area_blend t.property (rx e he) (ry e he)
    (h e (List.dropLast_subset _ he))

def bands (B : List (Block A)) (lo hi : Block A → Table) : Set (State A) :=
  {p | ∀ e ∈ B, Box (lo e) (hi e) (read p e)}

theorem along_bands (B : List (Block A)) (lo hi : Block A → Table) :
    Along B (bands B lo hi) := by
  intro x hx y hy t z h e he
  rw [h e he]
  exact blend_mem (hx e he) (hy e he) t.property

assert_kernel_only Along.remark
assert_kernel_only must_zero
assert_kernel_only network
assert_kernel_only Along.regular
assert_kernel_only along_bands

end
end TetraStereo.Combinatorics.Universal.Flip.Tree
