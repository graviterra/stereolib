import TetraStereo.Combinatorics.UniversalPathStabilizer

/-! # Finite gains without a known common reference

Register each shared set separately, using only the charts of its two
blocks. A noncollinear shared triangle leaves at most one further option.
The second option must still be checked on the rest of the shared set. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
open HexagonStrip

variable {I B : Type} {S : B → I → Prop} {E : B → B → Prop}
  {p : B → I → V} {q : I → V} {T U : B → Motion}

noncomputable section

def Consistent (S : B → I → Prop) (E : B → B → Prop) (p : B → I → V) :=
  ∀ a b, E a b → ∀ i j, S a i → S b i → S a j → S b j →
    ‖p a i - p a j‖^2 = ‖p b i - p b j‖^2

theorem registration_iff : Consistent S E p ↔ ∃ M, Aligns S E p M := by
  classical
  constructor
  · intro h
    have each (a b : B) : ∃ F : Motion, E a b → ∀ i, S a i → S b i →
        F (p b i) = p a i := by
      by_cases e : E a b
      · let ix := {i // S a i ∧ S b i}
        obtain ⟨F,eq⟩ := (motion_iff (p := fun i : ix => p b i) (q := fun i => p a i)).mp
          (fun i j => (h a b e _ _ i.2.1 i.2.2 j.2.1 j.2.2).symm)
        exact ⟨F,fun _ i u v => eq ⟨i,u,v⟩⟩
      exact ⟨1,fun edge => (e edge).elim⟩
    choose M ok using each
    exact ⟨M,ok⟩
  rintro ⟨M,h⟩ a b e i j u v l r
  rw [← h a b e i u v,← h a b e j l r,← dist_eq_norm,← dist_eq_norm,(M a b).dist_eq]

def TriangleLinks (S : B → I → Prop) (E : B → B → Prop) (p : B → I → V) :=
  ∀ a b, E a b → ∃ i j k, S a i ∧ S b i ∧ S a j ∧ S b j ∧ S a k ∧ S b k ∧
    cp (p a j - p a i) (p a k - p a i) ≠ 0

def selectGain (M R : B → B → Motion) (bits : B → B → Bool) (a b : B) :=
  if bits a b then R a b * M a b else M a b

theorem gains {M} (base : Aligns S E p M) (rank : TriangleLinks S E p) :
    ∃ R, ∀ g, Aligns S E p g → ∃ bits, ∀ a b, E a b → selectGain M R bits a b = g a b := by
  classical
  have each (a b : B) : ∃ R : Motion, ∀ g, Aligns S E p g → E a b →
      g a b = M a b ∨ g a b = R * M a b := by
    by_cases e : E a b
    · obtain ⟨i,j,k,u,v,l,r,x,y,nz⟩ := rank a b e
      refine ⟨reflectAt (p a i) (cp (p a j - p a i) (p a k - p a i)),?_⟩
      intro g h _
      have fix (z) (s : S a z) (t : S b z) :
          (g a b * (M a b)⁻¹) (p a z) = p a z := by
        rw [IsometryEquiv.mul_apply,← base a b e z s t,IsometryEquiv.inv_apply_self,
          h a b e z s t,base a b e z s t]
      rcases triangle_fix nz rfl (fix i u v) (fix j l r) (fix k x y) with iden|mirror
      · exact .inl (mul_inv_eq_one.mp iden)
      exact .inr (mul_inv_eq_iff_eq_mul.mp mirror)
    exact ⟨1,fun _ _ edge => (e edge).elim⟩
  choose R ok using each
  refine ⟨R,fun g h => ⟨fun a b => decide (g a b ≠ M a b),?_⟩⟩
  intro a b e
  by_cases eq : g a b = M a b
  · simp [selectGain,eq]
  simp only [selectGain,decide_eq_true_eq,if_pos eq]
  exact ((ok a b g h e).resolve_left eq).symm

theorem binary_iff (carrier : Carrier S E) (cover : ∀ i, ∃ a, S a i)
    (same : Consistent S E p) (rank : TriangleLinks S E p) :
    ∃ M R, Aligns S E p M ∧ ((∃ q, Local S p q) ↔
      ∃ bits, Aligns S E p (selectGain M R bits) ∧ Balanced E (selectGain M R bits)) := by
  obtain ⟨M,base⟩ := registration_iff.mp same
  obtain ⟨R,all⟩ := gains base rank
  refine ⟨M,R,base,?_⟩
  rw [gluing_iff carrier cover]
  constructor
  · rintro ⟨g,align,bal⟩
    obtain ⟨bits,agree⟩ := all g align
    obtain ⟨T,pot⟩ := closure_iff.mp bal
    refine ⟨bits,?_,closure_iff.mpr ⟨T,?_⟩⟩
    · intro a b e
      rw [agree a b e]
      exact align a b e
    intro a b e
    rw [agree a b e]
    exact pot a b e
  rintro ⟨bits,h,k⟩
  exact ⟨_,h,k⟩

assert_kernel_only registration_iff
assert_kernel_only gains
assert_kernel_only binary_iff
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
