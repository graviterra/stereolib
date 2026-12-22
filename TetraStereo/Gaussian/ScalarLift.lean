import TetraStereo.Gaussian.ScalarFibres

/-!
# Graviterra — lifting an identification of ranked tests to a linear isomorphism

Under the model hypotheses of ScalarFibres, including independent readouts
and coset compactness, the identification lifts. The construction works with
arbitrary parameter sets of size below the uncountable cardinal of readouts.
A single equivalence carries every named test and intertwines every pair
of named operators whose graphs are interpreted by the same label.
-/

noncomputable section
namespace Graviterra.ScalarLift

open Set Function Cardinal Graviterra.ScalarWitness Graviterra.ScalarFibres
open Graviterra.ScalarMatch
open scoped Cardinal

variable {κ : Cardinal.{0}} {I X Y : Type} {D : Language}

/-- Every finite list in a one-point extension uses a finite
subset of the old pairs. No injectivity assumption is needed. -/
theorem unpack {Z : Type} [Fintype I] {s : Set Z} (a : Z) (u : I → Z)
    (hu : ∀ i, u i ∈ insert a s) :
    ∃ (t : Finset s) (f : I → Option ↥t),
      u = (plug (fun j : t => j.val.val) a) ∘ f := by
  classical
  have h (i) : ∃ j : Option s, u i = plug (fun j : s => j.val) a j := by
    rcases mem_insert_iff.mp (hu i) with he | he
    · exact ⟨none,he⟩
    exact ⟨some ⟨u i,he⟩,rfl⟩
  choose g hg using h
  let t := (Finset.univ.image g).eraseNone
  have into (i) : ∃ j : Option ↥t, u i = plug (fun v : t => v.val.val) a j := by
    rw [hg i]
    have hi : g i ∈ Finset.univ.image g := Finset.mem_image_of_mem g (Finset.mem_univ i)
    cases eq : g i with
    | none => exact ⟨none,rfl⟩
    | some j =>
      rw [eq] at hi
      exact ⟨some ⟨j,Finset.mem_eraseNone.mpr hi⟩,rfl⟩
  choose f hf using into
  exact ⟨t,f,funext hf⟩

variable [AddCommGroup X] [AddCommGroup Y]
variable (M : Model D X κ) (N : Model D Y κ)

/-- Test every tuple assembled from this list of matched pairs. -/
def tests (l : List (X × Y)) : Prop :=
  ∀ {I : Type} [Fintype I] (u : I → X × Y), (∀ i, u i ∈ l) →
    ∀ P : D.Pred I, Prod.fst ∘ u ∈ M.ev P ↔ Prod.snd ∘ u ∈ N.ev P

theorem empty : tests M N [] := by
  intro I _ u h P
  have a : Prod.fst ∘ u = (0 : I → X) := funext fun i => by simpa using h i
  have b : Prod.snd ∘ u = (0 : I → Y) := funext fun i => by simpa using h i
  rw [a,b]
  exact iff_of_true (M.zero P) (N.zero P)

def fstOld {s : Set (X × Y)} (i : s) := i.val.1
def sndOld {s : Set (X × Y)} (i : s) := i.val.2

theorem agreed {s : Set (X × Y)} (hs : good (tests M N) s) :
    Same M N (fstOld (s := s)) (sndOld (s := s)) := by
  intro t P
  let l := t.toList.map (fun i : s => i.val)
  have hl : ∀ v ∈ l, v ∈ s := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact i.property
  exact hs l hl (fun j : t => j.val.val)
    (fun j => List.mem_map.mpr ⟨j.val, Finset.mem_toList.mpr j.property, rfl⟩) P

theorem adjoin {s : Set (X × Y)} {a : X} {b : Y}
    (h : ∀ c : Constraint D ↥s, a ∈ fibre M fstOld c ↔ b ∈ fibre N sndOld c) :
    good (tests M N) (insert (a,b) s) := by
  intro l hl I _ u hu P
  obtain ⟨t,f,he⟩ := unpack (a,b) u (fun i => hl _ (hu i))
  have hp := h ⟨t,D.pull f P⟩
  change plug (fun j : t => j.val.val.1) a ∈ M.ev (D.pull f P) ↔
    plug (fun j : t => j.val.val.2) b ∈ N.ev (D.pull f P) at hp
  rw [M.pull, N.pull] at hp
  have px : Prod.fst ∘ u = plug (fun j : t => j.val.val.1) a ∘ f := by
    rw [he]
    funext i
    simp only [comp_apply]
    cases f i <;> rfl
  have py : Prod.snd ∘ u = plug (fun j : t => j.val.val.2) b ∘ f := by
    rw [he]
    funext i
    simp only [comp_apply]
    cases f i <;> rfl
  rw [px,py]
  exact hp

theorem candidates (hκ : ℵ₀ < κ) (hxy : #(X ⊕ Y) ≤ κ) :
    Candidates (tests M N) κ := by
  refine ⟨empty M N, hxy, hκ, ?_⟩
  intro s _ hs a
  have h := agreed M N hs
  cases a with
  | inl x =>
    obtain ⟨p,d,hd,hb,hg⟩ := propose h x
    exact ⟨fun i => (x,p i), d, fun _ => rfl, hd, hb,
      fun i hi => adjoin M N (hg i hi)⟩
  | inr y =>
    obtain ⟨p,d,hd,hb,hg⟩ := propose (Same.symm _ _ _ _ h) y
    exact ⟨fun i => (p i, y), d, fun _ => rfl, hd, hb,
      fun i hi => adjoin M N (fun c => (hg i hi c).symm)⟩

def Named (F : X → X) (G : Y → Y) : Prop :=
  ∃ P : D.Pred Bool, (∀ u, u ∈ M.ev P ↔ F (u false) = u true) ∧
    (∀ u, u ∈ N.ev P ↔ G (u false) = u true)

def pair {Z : Type} (a b : Z) : Bool → Z
  | false => a
  | true => b

theorem named_pair {F : X → X} {G : Y → Y} (r : Named M N F G)
    (a b : X × Y) (h : tests M N [a,b]) : F a.1 = b.1 ↔ G a.2 = b.2 := by
  obtain ⟨P,hx,hy⟩ := r
  have hp := h (pair a b) (by intro i; cases i <;> simp [pair]) P
  rw [hx,hy] at hp
  exact hp

variable (K : Type) [Field K] [Module K X] [Module K Y]

/-- Scalar multiplication and the sum are represented in the common language. -/
structure LinearLanguage : Prop where
  scalar : ∀ k : K, Named M N (k • ·) (k • ·)
  sum : ∃ P : D.Pred (Option Bool),
    (∀ u, u ∈ M.ev P ↔ u (some false) + u (some true) = u none) ∧
    (∀ u, u ∈ N.ev P ↔ u (some false) + u (some true) = u none)

theorem linear (L : LinearLanguage M N K) : LinearTests (tests M N) K where
  eqn a b h := by
    simpa only [one_smul] using named_pair M N (L.scalar 1) a b h
  add a b c h := by
    obtain ⟨P,hx,hy⟩ := L.sum
    have hu : ∀ i, plug (pair a b) c i ∈ [a,b,c] := by
      rintro (_ | (_ | _)) <;> simp [pair, plug]
    have hp := h _ hu P
    rw [hx,hy] at hp
    exact hp.mp
  smul k a b h := (named_pair M N (L.scalar k) a b h).mp

def Interprets (g : X ≃ₗ[K] Y) : Prop :=
  ∀ {I : Type} [Fintype I] (P : D.Pred I) (u : I → X), u ∈ M.ev P ↔ g ∘ u ∈ N.ev P

/-- A single linear equivalence realizes the entire diagram and all
named operator identities, even if the family of tests is uncountable. -/
theorem lift {J : Type} (L : LinearLanguage M N K) (hκ : ℵ₀ < κ)
    (hxy : #(X ⊕ Y) ≤ κ) (F : J → X → X) (G : J → Y → Y)
    (graph : ∀ j, Named M N (F j) (G j)) :
    ∃ g : X ≃ₗ[K] Y, Interprets M N K g ∧ ∀ j x, g (F j x) = G j (g x) := by
  obtain ⟨g,hg,he⟩ := simultaneous _ (candidates M N hκ hxy) (linear M N K L) F G
    (fun j a b h => (named_pair M N (graph j) a b h).mp)
  refine ⟨g,?_,he⟩
  intro I _ P u
  let p := fun i => (u i, g (u i))
  let l := (Finset.univ : Finset I).toList.map p
  have hl : ∀ v ∈ l, v ∈ range (fun x => (x, g x)) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨u i,rfl⟩
  exact hg l hl p (fun i =>
    List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ i),rfl⟩) P

#print axioms lift
#print axioms adjoin
#print axioms candidates

end Graviterra.ScalarLift
