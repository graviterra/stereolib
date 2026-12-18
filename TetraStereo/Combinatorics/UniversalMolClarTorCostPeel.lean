import TetraStereo.Combinatorics.UniversalMolClarTorCostCylinder

/-! # Removing an unmeasured sector from local data

Suppose two completed laws agree on differences of tests coinciding
on a distinguished sector. Substitute an opposite bit from outside
the core, equal to the selected bit on that sector. Averaging over
a symmetry of each completed law removes the substituted bit. One
fixed marker pair handles tests involving at most two remaining bits.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {U S : Finset V}
  {P : Spin V → Prop} {p q : Law V}

/-- Equality after correction by an equally local test matching the first one on P. -/
def Relative (P : Spin V → Prop) (p q : Law V) :=
  ∀ S T : Finset V, S.card ≤ 4 → T.card ≤ 4 →
    ∀ G H, reads S G → reads T H → (∀ x, P x → G x = H x) →
      mean p G - mean p H = mean q G - mean q H

theorem relative {p₀ q₀ : Law V} (t : TestsOn univ p₀ q₀)
    (a : ∀ x, ¬P x → p x = p₀ x) (b : ∀ x, ¬P x → q x = q₀ x) : Relative P p q := by
  intro S T l k G H g u e
  have rep (v v₀ : Law V) (m : ∀ x, ¬P x → v x = v₀ x) :
      mean v G - mean v H = mean v₀ G - mean v₀ H := by
    rw [← mean_sub,← mean_sub]
    apply sum_congr rfl
    intro x _
    by_cases r : P x
    · simp only [e _ r,sub_self,mul_zero,mul_zero]
    rw [m _ r]
  rw [rep _ _ a,rep _ _ b,t S (subset_univ _) l _ g,t T (subset_univ _) k _ u]

def Holds (U : Finset V) (p q : Law V) (π : Equiv.Perm (Spin V)) :=
  (∀ x, p (π x) = p x) ∧ (∀ x, q (π x) = q x) ∧ ∀ x a, a ∈ U → π x a = x a

def Exterior (U : Finset V) (P : Spin V → Prop) (p q : Law V) (a : V) :=
  ∃ (b : V) (π : Equiv.Perm (Spin V)), Holds U p q π ∧
    (∀ x, π x b = !(x b)) ∧ ∀ x, P x → x a = !(x b)

theorem symmetry (π : Equiv.Perm (Spin V)) (a : ∀ x, p (π x) = p x) (H : Law V) :
    mean p (fun x => H x + H (π x)) = 2 * mean p H := by
  rw [mean_add,two_mul]
  congr 1
  unfold mean
  conv_rhs => rw [← Equiv.sum_comp π]
  exact sum_congr rfl fun _ _ => by rw [a]

theorem peel (r : Relative P p q) (u : S ⊆ U) (l : S.card ≤ 4) {a : V}
    (sa : a ∈ S) (ex : Exterior U P p q a) (G) (g : reads S G)
    (ih : ∀ H, reads (S.erase a) H → mean p H = mean q H) : mean p G = mean q G := by
  obtain ⟨b,π,⟨pp,pq,fix⟩,toggle,rep⟩ := ex
  let J := fun (v : Bool) (x : Spin V) => G (Function.update x a v)
  let H := fun x : Spin V => J (!(x b)) x
  have j (v) : reads (S.erase a) (J v) := by
    intro x y e
    unfold J
    apply g
    intro k m
    by_cases n : k = a
    · subst k; rw [Function.update_self,Function.update_self]
    · simp [Function.update_of_ne n,e k (mem_erase.mpr ⟨n,m⟩)]
  have h : reads (insert b (S.erase a)) H := by
    intro x y e
    unfold H
    rw [e b (mem_insert_self _ _)]
    exact j _ x y fun k m => e k (mem_insert_of_mem m)
  have c : (insert b (S.erase a)).card ≤ 4 :=
    (card_insert_le _ _).trans ((card_erase_add_one sa).trans_le l)
  have same (x) (m : P x) : G x = H x := by
    unfold H J
    rw [← rep x m,Function.update_eq_self]
  have avg : (fun x => H x + H (π x)) = fun x => J true x + J false x := by
    funext x
    unfold H
    rw [toggle,Bool.not_not]
    have z (v) : J v (π x) = J v x :=
      j v _ _ fun k m => fix x k (u (mem_of_mem_erase m))
    rw [z]
    cases x b <;> simp [add_comm]
  have z (v : Law V) (e : ∀ x, v (π x) = v x) :
      mean v (J true) + mean v (J false) = 2 * mean v H := by
    rw [← mean_add,← avg,symmetry π e]
  have t := r _ _ l c _ _ g h same
  have m := z p pp
  rw [ih _ (j true),ih _ (j false),z q pq] at m
  linarith

assert_kernel_only relative
assert_kernel_only peel

def Marker (U : Finset V) (P : Spin V → Prop) (p q : Law V) :=
  ∃ (a b : V) (π : Equiv.Perm (Spin V)), Holds U p q π ∧
    (∀ x, π x a = !(x a)) ∧ (∀ x, π x b = x b) ∧ ∀ x, P x → x a ≠ x b

theorem small (r : Relative P p q) (d : Marker U P p q)
    (u : S ⊆ U) (l : S.card ≤ 2) (G) (g : reads S G) : mean p G = mean q G := by
  obtain ⟨a,b,π,⟨pp,pq,fix⟩,ta,tb,diff⟩ := d
  let H := fun x : Spin V => if x a = x b then -(G x) else G x
  have t : reads (insert a (insert b S)) H := by
    intro x y e
    unfold H
    rw [e a (by simp),e b (by simp),g x y (fun k m => e k (by simp [m]))]
  have size : (insert a (insert b S)).card ≤ 4 := by
    have m := card_insert_le b S
    exact (card_insert_le _ _).trans (by omega)
  have z := r _ _ (l.trans (by decide)) size _ _ g t
    (fun x m => by simp [H,diff x m])
  have odd (x) : H x + H (π x) = 0 := by
    unfold H
    rw [ta,tb,g (π x) x (fun k m => fix x k (u m))]
    cases x a <;> cases x b <;> simp
  have zero (v : Law V) (e : ∀ x, v (π x) = v x) : mean v H = 0 := by
    have h := symmetry π e H
    simp only [odd] at h
    have k : mean v (fun _ => 0) = 0 := by simp [mean]
    linarith
  rw [zero p pp,zero q pq,sub_zero,sub_zero] at z
  exact z

theorem extract (r : Relative P p q) (d : Marker U P p q) (A : Finset V)
    (a : A.card ≤ 2) (e : ∀ u ∈ U, u ∉ A → Exterior U P p q u) : TestsOn U p q := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro u l G g
    by_cases m : S ⊆ A
    · exact small r d u ((card_le_card m).trans a) G g
    obtain ⟨k,m,n⟩ := not_subset.mp m
    exact peel r u l m (e k (u m) n) G g (ih _ (erase_ssubset m)
      ((erase_subset _ _).trans u) (card_erase_le.trans l))

assert_kernel_only small
assert_kernel_only extract
end
end TetraStereo.Clar.TorCost.Locality
