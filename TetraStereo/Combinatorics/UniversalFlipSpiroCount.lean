import TetraStereo.Combinatorics.UniversalFlipSpiro

/-!
# Products of path components at a shared vertex

The join test gives injectivity of restriction to pairs of component
classes. Surjectivity follows by translating a representative of the
new class to the shared vertex. Positions of all old unused labels can
be changed along a straight segment without disturbing the old class.
This also proves nonemptiness exactly when both pieces are nonempty.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open Set HexagonStrip
open scoped unitInterval

variable {A J : Type} {used : Set A} {R : Set (A → V)} {S : Set (J → V)}

theorem Supported.join_eq (old : Supported used R) {p q : A → V} (hp : p ∈ R)
    (same : ∀ i ∈ used, q i = p i) : JoinedIn R p q := by
  let f (t : I) (i : A) := p i + (t:ℝ) • (q i - p i)
  have cf : Continuous f := by unfold f; fun_prop
  refine ⟨⟨⟨f,cf⟩,?_,?_⟩,fun t => old _ hp (f t) ?_⟩
  · funext i; simp [f]
  · funext i; simp [f]
  intro i hi
  simp [f,same i hi]

theorem Translates.join_shift (shift : Translates S) {p : J → V} (hp : p ∈ S) (u : V) :
    JoinedIn S p (fun i => u + p i) := by
  let f (t : I) (i : J) := (t:ℝ) • u + p i
  have cf : Continuous f := by unfold f; fun_prop
  refine ⟨⟨⟨f,cf⟩,?_,?_⟩,fun t => shift _ hp ((t:ℝ) • u)⟩
  · funext i; simp [f]
  funext i; simp [f]

/-- Prescribed local path components have a common representative. -/
theorem attach_representatives (old : Supported used R) (e : J ↪ A) (a : J)
    (fresh : ∀ i, e i ∈ used → i = a) (shift : Translates S)
    {p : A → V} {q : J → V} (hp : p ∈ R) (hq : q ∈ S) :
    ∃ z ∈ attach R e S, JoinedIn R p z ∧ JoinedIn S q (z ∘ e) := by
  let u := p (e a) - q a
  let z := Function.extend e (fun i => u + q i) p
  have read : z ∘ e = fun i => u + q i := funext fun i => by simp [z,e.injective.extend_apply]
  have oldPath : JoinedIn R p z := by
    apply old.join_eq hp
    intro i hi
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [fresh j hi]
      exact (congrFun read a).trans (sub_add_cancel _ _)
    exact Function.extend_apply' _ _ _ h
  have newPath : JoinedIn S q (z ∘ e) := by
    rw [read]
    exact shift.join_shift hq u
  exact ⟨z,⟨oldPath.target_mem,newPath.target_mem⟩,oldPath,newPath⟩

theorem attach_nonempty_iff (old : Supported used R) (e : J ↪ A) (a : J)
    (fresh : ∀ i, e i ∈ used → i = a) (shift : Translates S) :
    (attach R e S).Nonempty ↔ R.Nonempty ∧ S.Nonempty := by
  constructor
  · rintro ⟨z,hr,hs⟩
    exact ⟨⟨z,hr⟩,⟨z ∘ e,hs⟩⟩
  rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  obtain ⟨z,hz,_⟩ := attach_representatives old e a fresh shift hp hq
  exact ⟨z,hz⟩

private def classPair (R : Set (A → V)) (e : J ↪ A) (S : Set (J → V)) (p : attach R e S) :
    ZerothHomotopy R × ZerothHomotopy S :=
  (Quotient.mk (pathSetoid R) ⟨p.val,p.property.1⟩,
    Quotient.mk (pathSetoid S) ⟨p.val ∘ e,p.property.2⟩)

private theorem class_eq_iff {X : Type} [TopologicalSpace X] {T : Set X} (x y : T) :
    Quotient.mk (pathSetoid T) x = Quotient.mk (pathSetoid T) y ↔
    JoinedIn T x.val y.val := by
  rw [joinedIn_iff_joined x.property y.property]
  exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s := pathSetoid T) h⟩

theorem attach_component_equiv (old : Supported used R) (e : J ↪ A) (a : J)
    (fresh : ∀ i, e i ∈ used → i = a) (shift : Translates S) :
    Nonempty (ZerothHomotopy (attach R e S) ≃ (ZerothHomotopy R × ZerothHomotopy S)) := by
  have eq (p q : attach R e S) :
      classPair R e S p = classPair R e S q ↔ Joined p q := by
    rw [← joinedIn_iff_joined p.property q.property,joined_attach_iff old e a fresh shift]
    simp only [classPair,Prod.mk.injEq]
    exact and_congr (class_eq_iff (T := R) ⟨_,p.property.1⟩ ⟨_,q.property.1⟩)
      (class_eq_iff (T := S) ⟨_,p.property.2⟩ ⟨_,q.property.2⟩)
  let f : ZerothHomotopy (attach R e S) → ZerothHomotopy R × ZerothHomotopy S :=
    Quotient.lift (s := pathSetoid (attach R e S)) (classPair R e S)
      (fun x y h => (eq x y).mpr h)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y
    refine Quotient.inductionOn₂ x y fun p q h => Quotient.sound ?_
    exact (eq p q).mp h
  rintro ⟨x,y⟩
  refine Quotient.inductionOn₂ x y fun p q => ?_
  obtain ⟨z,hz,hp,hq⟩ := attach_representatives old e a fresh shift p.property q.property
  refine ⟨Quotient.mk (pathSetoid (attach R e S)) ⟨z,hz⟩,?_⟩
  exact Prod.ext (Quotient.sound hp.symm.joined_subtype) (Quotient.sound hq.symm.joined_subtype)

/-- Exact multiplication for finite counts. The equivalence above
also handles infinite classes without the zero convention of Nat.card. -/
theorem attach_component_count (old : Supported used R) (e : J ↪ A) (a : J)
    (fresh : ∀ i, e i ∈ used → i = a) (shift : Translates S) :
    Nat.card (ZerothHomotopy (attach R e S)) =
      Nat.card (ZerothHomotopy R) * Nat.card (ZerothHomotopy S) := by
  obtain ⟨eq⟩ := attach_component_equiv old e a fresh shift
  rw [Nat.card_congr eq,Nat.card_prod]

assert_kernel_only attach_representatives
assert_kernel_only attach_nonempty_iff
assert_kernel_only attach_component_equiv
assert_kernel_only attach_component_count

end TetraStereo.Combinatorics.Universal.Flip.Cone
