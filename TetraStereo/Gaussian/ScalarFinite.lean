import TetraStereo.Gaussian.ScalarProjection

/-!
# Graviterra — the unary test criterion for exchanging two operators

Rank equality is assumed only on the single family of unary observations
below. This constructs the common languages, both linear models, and the
actual conjugacy (an involution on two copies).
-/

noncomputable section
namespace Graviterra.ScalarTerms

open Set Function ScalarWitness ScalarMeets ScalarPairs ScalarExchange Cardinal
open scoped Cardinal

variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ} {n : ℕ}

/-- The ambient signature consists of additive labels in the given geometry. -/
structure Ambient (S : Space V κ) where
  alg : Old V
  label : ∀ {I : Type} [Fintype I] {P : Set (I → V)}, alg.has P → S.G.label P
  zero : ∀ {I : Type} [Fintype I] {P : Set (I → V)}, alg.has P → 0 ∈ P
  diff : ∀ {I : Type} [Fintype I] {P : Set (I → V)}, alg.has P →
    ∀ {x y}, x ∈ P → y ∈ P → x - y ∈ P

variable (H : Ambient S) (D : Old V) (F : Bool → V → V)

def InAmbient : Prop :=
  ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P → H.alg.has P

def read (P : Set (Unit → V)) : Set V := {v | (fun _ => v) ∈ P}

lemma read_unary {P : Set (Unit → V)} (h : H.alg.has P) : S.G.unary (read P) :=
  S.G.vertical (H.label (H.alg.pull (fun _ : Unit => (none : Option Empty)) h))

def value (S : Space V κ) (P : Set (Sorts Unit n → V)) (X Y : V → V) : ℝ :=
  S.G.r (read (see X Y P))

def SameRanks (S : Space V κ) (D : Old V) (F : Bool → V → V) : Prop :=
  ∀ {n : ℕ} {P : Set (Sorts Unit n → V)}, D.has P →
    value S P (F false) (F true) = value S P (F true) (F false)

structure Facts : Prop where
  old : InAmbient H D
  graphs : ∀ i, H.alg.has (graph (F i))
  same : SameRanks S D F

variable {H D F} (h : Facts H D F)

include h in
theorem present [Fintype I] {R : Pair V I} (hr : term D F R) (b : Bool) :
    H.alg.has (R b) := by
  obtain ⟨_,_,hp,rfl⟩ := hr
  exact H.alg.observe (h.old hp) (h.graphs b) (h.graphs _)

include h in
theorem rank {P : Bool → Set V} (hp : term D F (one P)) (b c : Bool) :
    S.G.r (P b) = S.G.r (P c) := by
  obtain ⟨n,R,hr,he⟩ := hp
  have eq (i : Bool) : P i = read (two F R i) := by
    rw [← he]
    rfl
  rw [eq b,eq c]
  cases b <;> cases c
  · rfl
  · exact h.same hr
  · exact (h.same hr).symm
  · rfl

def basis (h : Facts H D F) : Basis S where
  test P := term D F (one P)
  unary hp b := read_unary H (present h hp b)
  rank hp := rank h hp
  full := old D F D.full
  conj hp hq := ScalarTerms.conj D F hp hq

def paired (h : Facts H D F) : System S where
  basis := basis h
  term := term D F
  full := old D F D.full
  conj := fun hp hq => ScalarTerms.conj D F hp hq
  pull f := ScalarTerms.pull D F f
  drop := ScalarTerms.drop D F
  direction := ScalarTerms.direction D F
  label hp b := H.label (present h hp b)
  zero hp b := H.zero (present h hp b)
  diff hp b := H.diff (present h hp b)
  add := by
    intro I _ P hp b u v hu hv
    have ht := present h hp b
    simpa only [zero_sub, sub_neg_eq_add] using H.diff ht hu (H.diff ht (H.zero ht) hv)

variable (K : Type) [Field K] [Module K V]

structure WithLinear (D : Old V) (K : Type) [Field K] [Module K V] : Prop where
  scalar : ∀ k : K, D.has (graph (k • ·))
  sum : D.has {u : Option Bool → V | u (some false) + u (some true) = u none}

theorem lin (h : Facts H D F) (hK : WithLinear D K) : Linear (paired h) K :=
  ⟨fun a => old _ _ (hK.scalar a),old _ _ hK.sum⟩

/-- The conjugacy lives on the space itself and transports every finite
normal form in each arity to the reversed orientation. -/
theorem simultaneous (h : Facts H D F) (hK : WithLinear D K)
    (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : V ≃ₗ[K] V,
      (∀ b x, g (F b x) = F (!b) (g x)) ∧
      (∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P →
        ∀ v, v ∈ P ↔ g ∘ v ∈ P) ∧
      ∀ {I : Type} [Fintype I] {n : ℕ} {P : Set (Sorts I n → V)}, D.has P →
        ∀ v, v ∈ see (F false) (F true) P ↔ g ∘ v ∈ see (F true) (F false) P := by
  obtain ⟨g,hg⟩ := implement _ K (lin K h hK) hκ size
  refine ⟨g,?_,fun {_} [_] {_} hp => hg (old _ _ hp),?_⟩
  · intro b x
    cases b
    · exact ((hg (graphs D F).1 (ScalarLift.pair x (F false x))).mp rfl).symm
    exact ((hg (graphs D F).2 (ScalarLift.pair x (F true x))).mp rfl).symm
  intro I _ n P hp
  exact hg (P := two F P) ⟨n,P,hp,rfl⟩

/-- The order-two version, without any extra order hypothesis. -/
theorem involution (h : Facts H D F) (hK : WithLinear D K)
    (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : (V × V) ≃ₗ[K] (V × V), Involutive g ∧
      (∀ b x, g (double (F b) x) = double (F (!b)) (g x)) ∧
      ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P →
        ∀ v, onBoth P v ↔ onBoth P (g ∘ v) := by
  obtain ⟨g,he,hold,_⟩ := simultaneous K h hK hκ size
  exact ⟨swapWith g,twice g,fun b => transport g _ _ (he b) (by simp [he]),
    fun {_} [_] {P} hp => fixed g P (hold hp)⟩

#print axioms paired
#print axioms simultaneous
#print axioms involution

end Graviterra.ScalarTerms
end
