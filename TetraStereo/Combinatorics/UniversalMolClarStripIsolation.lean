import TetraStereo.Combinatorics.UniversalMolClarStripLocalSupport

/-! # Reading matching coefficients across a cut

Stripe probes distinguish not just a matching but also its
restriction to any closed cut. A mixed probe therefore picks
out at most one supported matching. This will turn rank-one
identities of evaluations into identities of actual coefficients.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q T V : Perm I}
  {U : Finset (Sites I)} {z w : Bits I} {f : Poly (Sites I)}

def Splice (U : Finset (Sites I)) (P Q T : Perm I) :=
  ∀ r, T r = if Sum.inr r ∈ U then P r else Q r

theorem Splice.unique (t : Splice U P Q T) (v : Splice U P Q V) : T = V :=
  Equiv.ext fun r => (t r).trans (v r).symm

def Probe (E : I → I → Prop) (P : Perm I) (z : Bits I) :=
  fits P z ∧ ∀ T, Allowed E T → fits T z → T = P

theorem Probe.value (u : Probe E P z) (e : Expansion E f) (m : P ∈ e.s) :
    eval (pt z) f = e.a P := by
  rw [e.value,sum_eq_single_of_mem P m]
  · exact if_pos u.1
  exact fun T t n => if_neg fun h => n (u.2 T (e.ok _ t) h)

variable [Fintype I]

theorem probe (a : Chart E) (p : Allowed E P) : ∃ z, Probe E P z := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨fun _ => false,fun _ => rfl,fun _ _ _ => Equiv.ext fun r => isEmptyElim r⟩
  | inr h =>
    obtain ⟨r⟩ := h
    obtain ⟨v,_,_,u,_⟩ := stripes a p r
    exact ⟨make P v,fun _ => rfl,u⟩

theorem splice_allowed (p : Allowed E P) (q : Allowed E Q)
    (ip : internal P U) (iq : internal Q U) :
    ∃ T : Perm I, Allowed E T ∧ Splice U P Q T := by
  let t (r) := if Sum.inr r ∈ U then P r else Q r
  have mem (r) : Sum.inl (t r) ∈ U ↔ Sum.inr r ∈ U := by
    unfold t
    split
    · exact ip _
    exact iq _
  have inj : Function.Injective t := by
    intro r s h
    have k : Sum.inr r ∈ U ↔ Sum.inr s ∈ U := by rw [← mem,h,mem]
    unfold t at h
    simp only [k] at h
    split at h
    · exact P.injective h
    exact Q.injective h
  refine ⟨ofBijective t (Finite.injective_iff_bijective.mp inj),?_,fun _ => rfl⟩
  intro r
  change E r (t r)
  unfold t
  split
  · exact p _
  exact q _

theorem Probe.local (u : Probe E P z) (p : Allowed E P) (t : Allowed E T)
    (ip : internal P U) (it : internal T U)
    (h : ∀ r, Sum.inr r ∈ U → z (.inl (T r)) = z (.inr r)) :
    ∀ r, Sum.inr r ∈ U → T r = P r := by
  obtain ⟨D,ok,s⟩ := splice_allowed t p it ip
  have fit : fits D z := by
    intro r
    rw [s r]
    split
    · next m => exact h r m
    exact u.1 r
  intro r m
  rw [← u.2 D ok fit,s r,if_pos m]

theorem Probe.splice (u : Probe E P z) (v : Probe E Q w) (p : Allowed E P)
    (q : Allowed E Q) (t : Allowed E T) (ip : internal P U) (iq : internal Q U)
    (it : internal T U) (fit : fits T (mix U z w)) : Splice U P Q T := by
  intro r
  split
  · next m =>
    refine u.local p t ip it (fun s k => ?_) r m
    simpa only [mix,if_pos k,if_pos ((it s).mpr k)] using fit s
  · next n =>
    have comp (W : Perm I) (h : internal W U) : internal W Uᶜ := by
      intro s;rw [mem_compl,mem_compl,h s]
    refine v.local q t (comp Q iq) (comp T it) (fun s k => ?_) r (mem_compl.mpr n)
    have x := mem_compl.mp k
    simpa only [mix,if_neg x,if_neg (mt (it s).mp x)] using fit s

theorem mixed_value (e : Expansion E f) (closed : ∀ T ∈ e.s, internal T U)
    (p : P ∈ e.s) (q : Q ∈ e.s) (u : Probe E P z) (v : Probe E Q w)
    (active : eval (pt (mix U z w)) f ≠ 0) :
    ∃ T ∈ e.s, Splice U P Q T ∧ eval (pt (mix U z w)) f = e.a T := by
  obtain ⟨T,t,h⟩ := e.compatible _ active
  have uniq (V) (m : V ∈ e.s) (k : fits V (mix U z w)) : Splice U P Q V :=
    u.splice v (e.ok _ p) (e.ok _ q) (e.ok _ m) (closed _ p) (closed _ q) (closed _ m) k
  refine ⟨T,t,uniq T t h,?_⟩
  rw [e.value,sum_eq_single_of_mem T t]
  · exact if_pos h
  exact fun V m n => if_neg fun k => n ((uniq _ m k).unique (uniq _ t h))

assert_kernel_only probe
assert_kernel_only mixed_value
end
end TetraStereo.Clar.Hex.Strip
