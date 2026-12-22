import TetraStereo.Gaussian.ScalarLocalSelected

/-!
# Graviterra — closure under arithmetic preservers

Only use preservers whose own graphs lie in the arithmetic table.
This closure is rank closed and contains the full arithmetic center,
even if the original diagram is separable. Every specialization
experiment still works over this enlargement.
-/

noncomputable section
namespace Graviterra.ArithmeticClosure

open Function Set Hat ScalarTerms ScalarTable ScalarChain ScalarClosed
variable {S : Hat.System} {D E : Old (Space S)} {J : Type} [Fintype J]
  {P : Set (J → Space S)} {X : Space S →+ Space S}

def hull (D : Old (Space S)) : Old (Space S) where
  has := fun P => (ambient S).alg.has P ∧
    ∀ T : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph T) →
      Preserves D T → (invariant T).has P
  full := ⟨(ambient S).alg.full,fun T _ _ => (invariant T).full⟩
  cap := fun hp hq => ⟨(ambient S).alg.cap hp.1 hq.1,
    fun T t k => (invariant T).cap (hp.2 T t k) (hq.2 T t k)⟩
  sub := by
    intro I K _ _ f P hp
    exact ⟨(ambient S).alg.sub f hp.1,fun T t k => (invariant T).sub f (hp.2 T t k)⟩
  drop := fun hp => ⟨(ambient S).alg.drop hp.1,fun T t k => (invariant T).drop (hp.2 T t k)⟩
  diag := ⟨(ambient S).alg.diag,fun T _ _ => (invariant T).diag⟩

theorem inside (D : Old (Space S)) : InAmbient (ambient S) (hull D) :=
  fun {_} [_] {_} hp => hp.1

theorem contains (hd : InAmbient (ambient S) D) : ScalarJoint.Contains D (hull D) :=
  fun {_} [_] {_} hp => ⟨hd hp,fun _ _ h => h hp⟩

theorem mono (inc : ScalarJoint.Contains D E) : ScalarJoint.Contains (hull D) (hull E) :=
  fun {_} [_] {_} hp => ⟨hp.1,fun T t h => hp.2 T t (fun {_} [_] {_} a => h (inc a))⟩

theorem keeps (hx : (ambient S).alg.has (ScalarTerms.graph X)) (h : Preserves D X) :
    Preserves (hull D) X :=
  fun {_} [_] {_} hp => hp.2 X hx h

theorem keep_iff (hd : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    Preserves (hull D) X ↔ Preserves D X :=
  ⟨fun h {_} [_] {_} hp => h (contains hd hp),keeps hx⟩

theorem idempotent : (hull (hull D)).has P ↔ (hull D).has P :=
  ⟨fun hp => ⟨hp.1,fun T t h => hp.2 T t (keeps t h)⟩,contains (inside D)⟩

theorem closed (D : Old (Space S)) : ScalarGenerated.Closed (ambient S) (hull D) := by
  intro K _ Q hq app
  refine ⟨hq,fun T t k => ?_⟩
  exact ScalarClosed.keeps (ranks S) (inside D) t (keeps t k) (P := Q) ⟨hq,app⟩

theorem linear (D : Old (Space S)) [Module ℚ (Space S)] : WithLinear (hull D) ℚ := by
  refine ⟨fun q => ⟨(Hat.linear S).scalar q,?_⟩,⟨(Hat.linear S).sum,?_⟩⟩
  · exact fun T _ _ v h => (map_rat_smul T q (v false)).symm.trans (congrArg T h)
  exact fun T _ _ v h => (map_add T _ _).symm.trans (congrArg T h)

theorem center (D : Old (Space S)) {X : Space S → Space S} (h : Central (ambient S) X) :
    (hull D).has (ScalarTerms.graph X) :=
  ⟨h.1,fun T t _ _ v => (h.2 T t _).trans (congrArg T v)⟩

variable {A : Type} {C : A → Space S →+ Space S} {q : ℕ → A} {U : ℕ → Space S →+ Space S}
  (h : Setup (ambient S) D C q U)

include h
theorem setup : Setup (ambient S) (hull D) C q U := by
  refine ⟨h.ranks,inside D,h.inj,h.ordinary,h.joint,h.commute,
    fun c => keeps (h.ordinary.has c) (h.keepC c),
    fun j => keeps (h.joint.has (.inr j)) (h.keepU j),?_⟩
  intro j
  obtain ⟨L,hl,k,a,b⟩ := h.orbit j
  exact ⟨L,hl,keeps (X := L.toAddMonoidHom) hl k,a,b⟩

theorem admissible [Module ℚ (Space S)] : Admissible (hull D) (U 0) :=
  ScalarChain.admissible (setup h) (linear D)

#print axioms contains
#print axioms mono
#print axioms keep_iff
#print axioms idempotent
#print axioms closed
#print axioms center
#print axioms setup
#print axioms admissible

end Graviterra.ArithmeticClosure
end
