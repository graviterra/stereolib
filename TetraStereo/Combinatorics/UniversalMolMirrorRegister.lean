import TetraStereo.Combinatorics.UniversalMolMirrorFrame

/-!
# Symmetry of an injective labelled realization without enumerating permutations

Choose three noncollinear source atoms. Guess their images. Registration
then forces every other image. Even if the pair constraints are checked
with independent existential choices, injectivity forces all occurrences
of an atom to agree. The only input from the graph is the four-argument
relation compatible i j x y for the proposed correspondence (i,j) ↦ (x,y).
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror
open HexagonStrip MolIdeal
variable {I : Type}

abbrev Relation (I : Type) := I → I → I → I → Bool

def Symmetric (ok : Relation I) (f : I → V) : Prop :=
  ∃ σ : Equiv.Perm I, (∀ i j, ok i j (σ i) (σ j) = true) ∧
    ∃ g, Michel.improper g ∧ ∀ i, g (f i) = f (σ i)

def Trial (ok : Relation I) (f : I → V) (a b c A B C : I) : Prop :=
  Triangle (f a) (f b) (f c) (f A) (f B) (f C) ∧
  ∀ i j, ∃ x y, Reads (f a) (f b) (f c) (f A) (f B) (f C) (f i) (f x) ∧
    Reads (f a) (f b) (f c) (f A) (f B) (f C) (f j) (f y) ∧
    ok i j x y = true

def Flat (f : I → V) (a : I) : Prop :=
  ∀ b c x, Three.vol (f a) (f b) (f c) (f x) = 0

variable {ok : Relation I} {f : I → V} {a b c A B C : I}

theorem symmetric_empty (h : ∀ _ : I, False) : Symmetric ok f :=
  ⟨Equiv.refl I,fun i => (h i).elim,Michel.reflection,Michel.reflection_improper,
    fun i => (h i).elim⟩

theorem Flat.symmetric (flat : Flat f a) (refl : ∀ i j, ok i j i j = true) : Symmetric ok f := by
  refine ⟨Equiv.refl I,refl,(distance_mirror_iff a f f).mpr ⟨fun _ _ => rfl,.inl ?_⟩⟩
  intro b c x
  have h := flat b c x
  rwa [show Three.vol (f a) (f b) (f c) (f x) = volumeAt a f b c x from by
    simp [Three.vol,volumeAt,det]; ring] at h

theorem unframed (h : ¬∃ b c, Good (f a) (f b) (f c)) : Flat f a := by
  intro b c x
  exact by_contra fun nz => h ⟨b,c,good_of_vol nz⟩

theorem Symmetric.trial (h : Symmetric ok f) (a b c : I) : ∃ A B C, Trial ok f a b c A B C := by
  obtain ⟨σ,l,g,iso,e⟩ := h
  refine ⟨σ a,σ b,σ c,triangle_of_improper iso (e a) (e b) (e c),fun i j => ?_⟩
  exact ⟨σ i,σ j,reads_of_improper iso (e a) (e b) (e c) (e i),
    reads_of_improper iso (e a) (e b) (e c) (e j),l i j⟩

theorem Trial.symmetric [Finite I] (t : Trial ok f a b c A B C)
    (h : Good (f a) (f b) (f c)) (inj : Function.Injective f) : Symmetric ok f := by
  obtain ⟨g,iso,locate⟩ := register h t.1
  have hit (i : I) : ∃ x, g (f i) = f x := by
    obtain ⟨x,_,hx,_⟩ := t.2 i i
    exact ⟨x,(locate ..).mp hx⟩
  choose s e using hit
  have one : Function.Injective s := by
    intro i j eq
    apply inj
    apply iso.1.injective
    rw [e,e,eq]
  let σ := Equiv.ofBijective s ⟨one,Finite.surjective_of_injective one⟩
  refine ⟨σ,?_,g,iso,e⟩
  intro i j
  obtain ⟨x,y,hx,hy,o⟩ := t.2 i j
  change ok i j (s i) (s j) = true
  rw [inj ((e i).symm.trans ((locate ..).mp hx)),inj ((e j).symm.trans ((locate ..).mp hy))]
  exact o

theorem registration_iff [Finite I] (a : I) (inj : Function.Injective f)
    (refl : ∀ i j, ok i j i j = true) :
    (∀ b c, Good (f a) (f b) (f c) → ∃ A B C, Trial ok f a b c A B C) ↔ Symmetric ok f := by
  refine ⟨fun h => ?_,fun e b c _ => e.trial a b c⟩
  by_cases can : ∃ b c, Good (f a) (f b) (f c)
  · obtain ⟨b,c,g⟩ := can
    obtain ⟨A,B,C,t⟩ := h b c g
    exact t.symmetric g inj
  exact (unframed can).symmetric refl

assert_kernel_only Flat.symmetric
assert_kernel_only Symmetric.trial
assert_kernel_only Trial.symmetric
assert_kernel_only registration_iff
end TetraStereo.Combinatorics.UniversalStereo.MolMirror
