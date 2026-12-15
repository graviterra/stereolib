import TetraStereo.Combinatorics.UniversalPathLoop

/-! # Exact compatibility of arbitrary local distance tables

Every local table has its own realization. Neither a common reference
nor full affine rank is assumed. Each label must be covered, and the
links carrying it must connect its occurrences. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
open HexagonStrip

variable {I B : Type} {S : B → I → Prop} {E : B → B → Prop}
  {p : B → I → V} {q : I → V} {T U : B → Motion}

def Local (S : B → I → Prop) (p : B → I → V) (q : I → V) :=
  ∀ a i j, S a i → S a j → ‖p a i - p a j‖^2 = ‖q i - q j‖^2

def Places (S : B → I → Prop) (p : B → I → V) (T : B → Motion) (q : I → V) :=
  ∀ a i, S a i → T a (p a i) = q i

theorem local_iff : Local S p q ↔ ∃ T, Places S p T q := by
  constructor
  · intro h
    have each (a : B) : ∃ F : Motion, ∀ i : {i // S a i}, F (p a i) = q i :=
      (motion_iff (p := fun i : {i // S a i} => p a i) (q := fun i => q i)).mp
        (fun i j => h _ _ _ i.2 j.2)
    choose T ok using each
    exact ⟨T,fun a i hi => ok a ⟨i,hi⟩⟩
  rintro ⟨T,ok⟩ a i j hi hj
  rw [← ok a i hi,← ok a j hj,← dist_eq_norm,← dist_eq_norm,(T a).dist_eq]

def Aligns (S : B → I → Prop) (E : B → B → Prop) (p : B → I → V) (g : B → B → Motion) :=
  ∀ a b, E a b → ∀ i, S a i → S b i → g a b (p b i) = p a i

def Carrier (S : B → I → Prop) (E : B → B → Prop) :=
  ∀ (i : I) (f : B → V), (∀ a b, E a b → S a i → S b i → f a = f b) →
    ∀ a b, S a i → S b i → f a = f b

noncomputable def relative (T : B → Motion) (a b : B) := (T a)⁻¹ * T b

theorem integrates_relative (E : B → B → Prop) (T : B → Motion) :
    Integrates E (relative T) T := by
  intro a b _
  simp [relative]

theorem Places.aligns (ok : Places S p T q) (E : B → B → Prop) :
    Aligns S E p (relative T) := by
  intro a b _ i ha hb
  rw [relative,IsometryEquiv.mul_apply,ok b i hb,← ok a i ha,IsometryEquiv.inv_apply_self]

variable {g : B → B → Motion}

theorem assemble (carrier : Carrier S E) (align : Aligns S E p g) (pot : Integrates E g T)
    (pick : I → B) (inside : ∀ i, S (pick i) i) :
    Places S p T (fun i => T (pick i) (p (pick i) i)) := by
  intro a i ha
  apply carrier i (fun b => T b (p b i)) _ a (pick i) ha (inside i)
  intro u v edge hu hv
  dsimp only
  rw [pot u v edge,IsometryEquiv.mul_apply,align u v edge i hu hv]

theorem gluing_iff (carrier : Carrier S E) (cover : ∀ i, ∃ a, S a i) :
    (∃ q, Local S p q) ↔ ∃ g, Aligns S E p g ∧ Balanced E g := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨T,ok⟩ := local_iff.mp h
    exact ⟨relative T,ok.aligns _,closure_iff.mpr ⟨T,integrates_relative _ _⟩⟩
  rintro ⟨g,align,ok⟩
  obtain ⟨T,pot⟩ := closure_iff.mp ok
  choose pick inside using cover
  exact ⟨_,local_iff.mpr ⟨T,assemble carrier align pot pick inside⟩⟩

/-- For nonlocal predicates keep the absolute component poses. A root
orientation may matter even in one connected component. -/
theorem filtered_iff (carrier : Carrier S E) (pick : I → B) (inside : ∀ i, S (pick i) i)
    (test : (I → V) → Prop) :
    (∃ q, Local S p q ∧ test q) ↔ ∃ g T, Aligns S E p g ∧ Integrates E g T ∧
      test (fun i => T (pick i) (p (pick i) i)) := by
  constructor
  · rintro ⟨q,h,t⟩
    obtain ⟨T,ok⟩ := local_iff.mp h
    refine ⟨relative T,T,ok.aligns _,integrates_relative _ _,?_⟩
    exact (show (fun i => T (pick i) (p (pick i) i)) = q from
      funext fun i => ok _ _ (inside i)).symm ▸ t
  rintro ⟨g,T,h,k,t⟩
  exact ⟨_,local_iff.mpr ⟨T,assemble carrier h k pick inside⟩,t⟩

def Fixes (S : B → I → Prop) (p : B → I → V) (h : B → Motion) :=
  ∀ a i, S a i → h a (p a i) = p a i

/-- Exact duplication criterion, including collinear and coincident charts. -/
theorem gauge_iff {z : I → V} (cover : ∀ i, ∃ a, S a i)
    (left : Places S p T q) (right : Places S p U z) :
    (∀ i j, ‖q i - q j‖^2 = ‖z i - z j‖^2) ↔
    ∃ (F : Motion) (h : B → Motion), Fixes S p h ∧ ∀ a, U a = F * T a * h a := by
  rw [motion_iff]
  constructor
  · rintro ⟨F,same⟩
    refine ⟨F,fun a => (F * T a)⁻¹ * U a,?_,fun a => (mul_inv_cancel_left _ _).symm⟩
    intro a i ha
    rw [IsometryEquiv.mul_apply,right a i ha,← same,← left a i ha,
      ← IsometryEquiv.mul_apply F (T a),IsometryEquiv.inv_apply_self]
  rintro ⟨F,h,fixed,eq⟩
  refine ⟨F,fun i => ?_⟩
  obtain ⟨a,ha⟩ := cover i
  rw [← right a i ha,eq,IsometryEquiv.mul_apply,fixed _ _ ha,IsometryEquiv.mul_apply,left _ _ ha]

assert_kernel_only local_iff
assert_kernel_only gluing_iff
assert_kernel_only filtered_iff
assert_kernel_only gauge_iff
end TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
