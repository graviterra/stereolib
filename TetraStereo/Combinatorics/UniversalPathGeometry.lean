import TetraStereo.Combinatorics.UniversalPathMixed
import TetraStereo.Combinatorics.UniversalPathReach
import TetraStereo.Combinatorics.UniversalAtlasHeightPair

/-!
# Recovery on overlapping rings from measurements along short walks

Only the reference realization needs usable interior quadruples.
A comparison realization may have any degeneracies compatible with
the supplied data. Absolute hands are unnecessary for table recovery.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open HexagonStrip HexagonCage Atlas.Height

variable {I : Type} {E : I → I → Prop} (p q : I → V)

def Same (i j : I) := table p i j = table q i j

def Solid (a b c d : I) := vol p a b c d ≠ 0

def Seam (x a b c y : I) := 0 < area p a b c ∧ side p a b c x y = side q a b c x y

theorem same_sym (i j : I) (e : Same p q i j) : Same p q j i := by
  unfold Same table at *
  rwa [norm_sub_rev (p j),norm_sub_rev (q j)]

theorem rectangular (L R : Four I) {x y : I} (left : L.vol p ≠ 0) (right : R.vol p ≠ 0)
    (h : Block L R (Same p q) x y) : Same p q x y := by
  have exactP : Block L R (Exact p (table p)) x y :=
    ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have nz : mixed L R (table p) ≠ 0 := by
    rw [mixed_exact L R exactP.1]
    exact mul_ne_zero left right
  have exactQ : Block L R (Exact q (table p)) x y := h
  exact (corner_exact L R exactP nz).symm.trans (corner_exact L R exactQ nz)

theorem rule : Reach.Rule (Same p q) (Solid p) := by
  intro x y a b c d solid back l r
  let A : Four I := ⟨a,b,c,d⟩
  exact rectangular p q A A solid solid ⟨back,l,fun i hi => same_sym p q _ _ (r i hi)⟩

theorem rule3 : Reach.Rule3 (Same p q) (Seam p q) := by
  intro x y a b c seam back l r
  refine pair_side ?_ seam.1 seam.2
  intro i hi j hj
  have mem : j ∈ [a,b,c] ∨ j = x ∨ j = y := by simpa [or_assoc] using hj
  rcases mem with inBase|rfl|rfl
  · exact back i hi _ inBase
  · exact same_sym p q _ _ (l i hi)
  exact same_sym p q _ _ (r i hi)

theorem radius_four (read : ∀ i j, Reach.Near E 4 i j → Same p q i j)
    (cover : Reach.Cover E (Solid p)) : table p = table q :=
  funext fun i => funext fun j => Reach.all_pairs (rule p q) read cover i j

theorem radius_three (read : ∀ i j, Reach.Near E 3 i j → Same p q i j)
    (cover : Reach.SignedCover E (Solid p) (Seam p q)) : table p = table q :=
  funext fun i => funext fun j =>
    Reach.signed_pairs (same_sym p q) (rule p q) (rule3 p q) read cover i j

theorem unique_four (read : ∀ i j, Reach.Near E 4 i j → Same p q i j)
    (cover : Reach.Cover E (Solid p)) : Proper p q ∨ Proper p (-q) :=
  Atlas.proper_or_neg (fun i j => congrFun (congrFun (radius_four p q read cover) i) j)

theorem unique_three (read : ∀ i j, Reach.Near E 3 i j → Same p q i j)
    (cover : Reach.SignedCover E (Solid p) (Seam p q)) : Proper p q ∨ Proper p (-q) :=
  Atlas.proper_or_neg (fun i j => congrFun (congrFun (radius_three p q read cover) i) j)

assert_kernel_only rectangular
assert_kernel_only rule
assert_kernel_only rule3
assert_kernel_only radius_four
assert_kernel_only radius_three
assert_kernel_only unique_four
assert_kernel_only unique_three
end TetraStereo.Combinatorics.UniversalStereo.Path
