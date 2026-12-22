import TetraStereo.Gaussian.ScalarFinite

/-!
# Graviterra — rank-nullity for arbitrary labeled graphs

The primitive rank-nullity rule is for a projection. Applying it on the
graph in two different coordinate orders gives the rule for any map
whose graph is a label, restricted to any labeled domain.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J W : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S}

/-- Ordinary finite rank, arity symmetry, and the addition predicate. -/
structure Ranks (H : Ambient S) : Prop where
  add : H.alg.has {u : Option Bool → V | u (some false) + u (some true) = u none}
  empty : ∀ {I : Type} [Fintype I], S.G.d ({0} : Set (I → V)) = 0
  whole : ∀ {I : Type} [Fintype I], S.G.d (univ : Set (I → V)) = (Fintype.card I : ℝ)
  strict : ∀ {I : Type} [Fintype I] {P Q : Set (I → V)},
    H.alg.has P → H.alg.has Q → P ⊆ Q → P ≠ Q → S.G.d P < S.G.d Q
  one : ∀ {P : Set (Unit → V)}, H.alg.has P → S.G.d P = S.G.r (read P)
  flip : ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)}, H.alg.has P →
    S.G.d P = S.G.d {u : J ⊕ I → V | u ∘ Sum.swap ∈ P}

def plot (f : (I → V) → (J → V)) : Set (I ⊕ J → V) :=
  {u | u ∘ Sum.inr = f (u ∘ Sum.inl)}

def onSet (f : (I → V) → (J → V)) (P : Set (I → V)) : Set (I ⊕ J → V) :=
  plot f ∩ {u | u ∘ Sum.inl ∈ P}

def part (f : (I → V) → (J → V)) (P : Set (I → V)) := {u ∈ P | f u = 0}

def rev (P : Set (I ⊕ J → V)) := {u : J ⊕ I → V | u ∘ Sum.swap ∈ P}

variable (T : Ranks H) (f : (I → V) → (J → V)) (P : Set (I → V))

omit [AddCommGroup V] in
lemma left_on : left (onSet f P) = P := by
  ext u
  exact ⟨fun ⟨_,h,e⟩ => e ▸ h.2,fun h => ⟨Sum.elim u (f u), ⟨rfl,h⟩,rfl⟩⟩

omit [AddCommGroup V] in
lemma left_rev : left (rev (onSet f P)) = f '' P := by
  ext u
  constructor
  · rintro ⟨v,⟨h,hp⟩,rfl⟩
    exact ⟨v ∘ Sum.inr,hp,h.symm⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨Sum.elim (f v) v,⟨rfl,hv⟩,rfl⟩

lemma ker_on (h : f 0 = 0) (hp : 0 ∈ P) :
    kernel (onSet f P) = {0} := by
  ext u
  change u = f 0 ∧ (0 : I → V) ∈ P ↔ u = 0
  simp only [h,hp,and_true]

lemma ker_rev : kernel (rev (onSet f P)) = part f P := by
  ext u
  change 0 = f u ∧ u ∈ P ↔ u ∈ P ∧ f u = 0
  rw [and_comm,eq_comm (a := f u)]

variable [Fintype I] [Fintype J] {f P}

lemma on_has (hf : H.alg.has (plot f)) (hp : H.alg.has P) :
    H.alg.has (onSet f P) :=
  H.alg.cap hf (H.alg.pull Sum.inl hp)

lemma part_has (hf : H.alg.has (plot f)) (hp : H.alg.has P) :
    H.alg.has (part f P) := by
  let s : I ⊕ J → Option I := Sum.elim some (fun _ => none)
  have he : part f P = P ∩ {u : I → V | plug u 0 ∘ s ∈ plot f} := by
    ext u
    change u ∈ P ∧ f u = 0 ↔ u ∈ P ∧ 0 = f u
    rw [eq_comm (a := f u)]
  rw [he]
  exact H.alg.cap hp (H.alg.sub s hf)

lemma left_has {Q : Set (I ⊕ J → V)} (h : H.alg.has Q) : H.alg.has (left Q) := by
  have e : left Q = {u | ∃ v, Sum.elim u v ∈ Q} := by
    ext u
    constructor
    · rintro ⟨w,hw,rfl⟩
      have eq : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
        funext i; cases i <;> rfl
      exact ⟨_,by rw [eq]; exact hw⟩
    exact fun ⟨v,hv⟩ => ⟨_,hv,rfl⟩
  rw [e]
  exact H.alg.project h

lemma image_has (hf : H.alg.has (plot f)) (hp : H.alg.has P) :
    H.alg.has (f '' P) := by
  rw [← left_rev]
  exact left_has (H := H) (H.alg.pull Sum.swap (on_has hf hp))

lemma map_zero (hf : H.alg.has (plot f)) : f 0 = 0 :=
  Eq.symm (show 0 = f 0 from H.zero hf)

include T

theorem nullity (hf : H.alg.has (plot f)) (hp : H.alg.has P) :
    S.G.d P = S.G.d (f '' P) + S.G.d (part f P) := by
  have h := on_has hf hp
  have h₁ := S.G.nullity (H.label h)
  have h₂ := S.G.nullity (H.label (show H.alg.has (rev (onSet f P)) from H.alg.pull Sum.swap h))
  rw [left_on, ker_on f P (map_zero hf) (H.zero hp), T.empty, add_zero] at h₁
  rw [left_rev, ker_rev] at h₂
  exact (h₁.symm.trans (T.flip h)).trans h₂

theorem image_eq [Fintype W] {g : (I → V) → (W → V)}
    (hf : H.alg.has (plot f)) (hg : H.alg.has (plot g)) (hp : H.alg.has P)
    (he : ∀ x ∈ P, f x = 0 ↔ g x = 0) :
    S.G.d (f '' P) = S.G.d (g '' P) := by
  have eq : part f P = part g P := by
    ext x
    exact and_congr_right (he x)
  have h := nullity T hf hp
  rw [eq,nullity T hg hp] at h
  exact (add_right_cancel h).symm

theorem mono {Q : Set (I → V)} (hp : H.alg.has P) (hq : H.alg.has Q) (h : P ⊆ Q) :
    S.G.d P ≤ S.G.d Q := by
  by_cases he : P = Q
  · rw [he]
  exact (T.strict hp hq h he).le

theorem bound (hp : H.alg.has P) : S.G.d P ≤ (Fintype.card I : ℝ) :=
  (mono T hp H.alg.full (subset_univ P)).trans_eq T.whole

theorem nonneg (hp : H.alg.has P) : 0 ≤ S.G.d P := by
  have bot : H.alg.has ({0} : Set (I → V)) := by
    have hh := H.alg.sub (fun b : Bool => if b then some () else none) H.alg.diag
    have eq : ({0} : Set (I → V)) = {u | ∀ i : I, 0 = u i} := by
      ext
      simp [funext_iff,eq_comm]
    rw [eq]
    exact H.alg.all (fun i => {u : I → V | 0 = u i})
      (fun i => H.alg.pull (fun _ : Unit => i) hh)
  exact (T.empty (I := I)).symm.trans_le (mono T bot hp (singleton_subset_iff.mpr (H.zero hp)))

#print axioms nullity
#print axioms image_eq
#print axioms bound
#print axioms nonneg

end Graviterra.ScalarTable
end
