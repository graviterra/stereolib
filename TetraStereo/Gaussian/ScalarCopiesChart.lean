import TetraStereo.Gaussian.HatDouble

/-!
# Graviterra — a simultaneous finite decomposition of the arithmetic vectors

One bijection to any positive finite power realizes every arithmetic
predicate coordinatewise. Consequently it intertwines all arithmetic
total maps. This is a statement about concrete vectors, independent
of any choice of an observed subdiagram.
-/

noncomputable section
namespace Graviterra.Hat.FiniteCopies

open Function Set ScalarTerms
variable {S : Hat.System} {E F : Type}

structure Chart (S : Hat.System) (E : Type) where
  out : Space S → E → Space S
  bij : Bijective out
  read : ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, (ambient S).alg.has P →
    ∀ v, v ∈ P ↔ ∀ i, (fun j => out (v j) i) ∈ P

namespace Chart
variable (c : Chart S E)

theorem natural (T : Space S → Space S) (h : (ambient S).alg.has (ScalarTerms.graph T))
    (x : Space S) (i : E) : c.out (T x) i = T (c.out x i) :=
  ((c.read h (ScalarLift.pair x (T x))).mp rfl i).symm

def rename (e : F ≃ E) : Chart S F where
  out x i := c.out x (e i)
  bij := by
    constructor
    · intro x y h
      apply c.bij.1
      ext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun h i
    intro y
    obtain ⟨x,h⟩ := c.bij.2 (y ∘ e.symm)
    exact ⟨x,funext fun i => (congrFun h (e i)).trans (congrArg y (e.symm_apply_apply _))⟩
  read h v := by
    rw [c.read h v]
    exact ⟨fun a i => a (e i),fun a j => by obtain ⟨i,rfl⟩ := e.surjective j; exact a i⟩

def single [Nonempty E] [Subsingleton E] (S : Hat.System) : Chart S E where
  out x _ := x
  bij := by
    let i : E := Classical.arbitrary _
    exact ⟨fun _ _ h => congrFun h i,fun y => ⟨y i,funext fun j => congrArg y (Subsingleton.elim _ _)⟩⟩
  read _ _ := ⟨fun h _ => h,fun h => h (Classical.arbitrary E)⟩

def extend (g : Space S ≃ Space S × Space S)
    (ok : ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, (ambient S).alg.has P →
      ∀ v, v ∈ P ↔ ScalarExchange.onBoth P (g ∘ v)) : Chart S (Option E) where
  out x i := i.elim (g x).1 (c.out (g x).2)
  bij := by
    constructor
    · intro x y h
      exact g.injective (Prod.ext (congrFun h none)
        (c.bij.1 (funext fun i => congrFun h (some i))))
    intro y
    obtain ⟨x,hx⟩ := c.bij.2 (y ∘ some)
    obtain ⟨u,hu⟩ := g.surjective (y none,x)
    refine ⟨u,?_⟩
    funext i
    change i.elim (g u).1 (c.out (g u).2) = _
    rw [hu]
    cases i with
    | none => rfl
    | some i => exact congrFun hx i
  read h v := by
    rw [ok h v,ScalarExchange.onBoth,c.read h (Prod.snd ∘ g ∘ v)]
    refine ⟨?_,fun a => ⟨a none,fun i => a (some i)⟩⟩
    rintro ⟨a,b⟩ (_|i)
    · exact a
    exact b i

end Chart

theorem charts (S : Hat.System) [Module ℚ (Space S)] (E : Type) [Fintype E] :
    Nonempty E → Nonempty (Chart S E) := by
  obtain ⟨g,hg⟩ := Hat.double S
  refine Fintype.induction_empty_option
    (P := fun A [_] => Nonempty A → Nonempty (Chart S A)) ?_ ?_ ?_ E
  · intro A B _ e ih ne
    exact ⟨(Classical.choice (ih (ne.map e.symm))).rename e.symm⟩
  · rintro ⟨x⟩; exact x.elim
  intro A _ ih _
  cases isEmpty_or_nonempty A with
  | inl empty =>
    letI : Subsingleton (Option A) := ⟨by rintro (_|x) (_|y) <;> first | rfl | exact isEmptyElim x | exact isEmptyElim y⟩
    exact ⟨Chart.single S⟩
  | inr ne =>
    exact ⟨(Classical.choice (ih ne)).extend g.toEquiv hg⟩

#print axioms Chart.natural
#print axioms Chart.rename
#print axioms Chart.extend
#print axioms charts

end Graviterra.Hat.FiniteCopies
end
