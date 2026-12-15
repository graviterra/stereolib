import TetraStereo.Combinatorics.UniversalPathMotion

/-! # Ordered closure in a possibly disconnected graph of local frames

Only one direction of an edge need be supplied. A backwards traversal
uses the inverse gain. No independence or commutativity is assumed. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Gluing

variable {B : Type} {G : Type} [Group G] {E : B → B → Prop} {g : B → B → G}
  {a b c : B} {x y : G}

inductive Product (E : B → B → Prop) (g : B → B → G) : B → B → G → Prop where
  | nil (a : B) : Product E g a a 1
  | step {a b : B} : E a b → Product E g a b (g a b)
  | rev {a b : B} {x : G} : Product E g a b x → Product E g b a x⁻¹
  | join {a b c : B} {x y : G} :
      Product E g a b x → Product E g b c y → Product E g a c (x*y)

def Balanced (E : B → B → Prop) (g : B → B → G) :=
  ∀ a x, Product E g a a x → x = 1

def Integrates (E : B → B → Prop) (g : B → B → G) (T : B → G) :=
  ∀ a b, E a b → T b = T a * g a b

theorem telescope {T : B → G} (ok : Integrates E g T)
    (path : Product E g a b x) : T b = T a * x := by
  induction path with
  | nil => simp
  | step h => exact ok _ _ h
  | rev _ ih => rw [ih,mul_inv_cancel_right]
  | join _ _ ih jh => rw [jh,ih,mul_assoc]

theorem determined (ok : Balanced E g) (p : Product E g a b x)
    (q : Product E g a b y) : x = y :=
  mul_inv_eq_one.mp (ok _ _ (p.join q.rev))

private def fromSet (E : B → B → Prop) (g : B → B → G) (a : B) :=
  {u : B | ∃ x, Product E g u a x}

private theorem nonempty (E : B → B → Prop) (g : B → B → G) (a : B) :
    (fromSet E g a).Nonempty := ⟨a,1,.nil _⟩

private noncomputable def root (E : B → B → Prop) (g : B → B → G) (a : B) :=
  Classical.choose (nonempty E g a)

private theorem same_root (h : E a b) : root E g a = root E g b := by
  have eq : fromSet E g a = fromSet E g b := by
    ext u
    constructor
    · rintro ⟨x,p⟩
      exact ⟨_,p.join (.step h)⟩
    rintro ⟨x,p⟩
    exact ⟨_,p.join (.rev (.step h))⟩
  unfold root
  have eq_pick (S T : Set B) (h : S.Nonempty) (k : T.Nonempty) (e : S=T) :
      Classical.choose h = Classical.choose k := by subst T; rfl
  exact eq_pick _ _ _ _ eq

theorem closure_iff : Balanced E g ↔ ∃ T, Integrates E g T := by
  constructor
  · intro ok
    have existsPath (a : B) : ∃ x, Product E g (root E g a) a x :=
      Classical.choose_spec (nonempty E g a)
    choose T path using existsPath
    refine ⟨T,fun a b h => determined ok (path b) ?_⟩
    rw [← same_root (g := g) h]
    exact (path a).join (.step h)
  rintro ⟨T,ok⟩ a x p
  exact mul_left_cancel (show T a * x = T a * 1 by rw [← telescope ok p,mul_one])

/-- One chosen root path per vertex suffices. On tree edges the check is
automatic if the two chosen paths are parent and child. -/
theorem chords_iff {r : B → B} {T : B → G} (shared : ∀ a b, E a b → r a = r b)
    (path : ∀ a, Product E g (r a) a (T a)) :
    Balanced E g ↔ ∀ a b, E a b → T a * g a b * (T b)⁻¹ = 1 := by
  constructor
  · intro ok a b h
    have p := (path a).join (.step h)
    rw [shared a b h] at p
    exact ok _ _ (p.join (path b).rev)
  intro h
  exact closure_iff.mpr ⟨T,fun a b e => (mul_inv_eq_one.mp (h a b e)).symm⟩

assert_kernel_only telescope
assert_kernel_only determined
assert_kernel_only closure_iff
assert_kernel_only chords_iff

end TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
