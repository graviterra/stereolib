import TetraStereo.Gaussian.CentralPartitionRecurrence

/-!
# Graviterra — removing the leading coefficient of a central relation

A central old map has a central generalized inverse under unary
splitting. Multiplying a relation by the support projection of its
leading coefficient gives a monic recurrence on the image vector.
Iterate down the exponents to remove all coefficients.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable
variable {V : Type} [AddCommGroup V] {D : Old V} {T : V →+ V}
  {κ : Cardinal.{0}} {W : ScalarMeets.Space V κ} {H : Ambient W}

theorem Central.regular (t : Central D T)
    (hd : InAmbient H D) (split : Events D) :
    ∃ G : V →+ V, Central D G ∧ ∀ x, T (G (T x)) = T x := by
  have b : Binary D (fun x y => T y = x) := D.pull Bool.not t.old
  have a : Stable D (fun x y => T y = x) :=
    fun A ha _ y h => (t.comm A ha y).trans (congrArg A h)
  obtain ⟨_,u,c⟩ := split _ b.domain a.domain
  obtain ⟨_,k,m⟩ := split _ b.vertical a.vertical
  obtain ⟨G,g⟩ := b.selector hd u k
  exact ⟨G,g.central a c m,fun x => ((g.test (T x) _).mp rfl).1.trans (u.fixes _ ⟨x,rfl⟩)⟩

def NoCentral (D : Old V) (X : AddMonoid.End V) (n : ℕ) :=
  ∀ (d : ℕ), d ≤ n → ∀ {I : Type} (s : Finset I) (k : I → ℕ), (∀ i ∈ s, k i < d) →
    ∀ A : I → V →+ V, (∀ i ∈ s, Central D (A i)) →
    ∀ x, (X^d) x + ∑ i ∈ s, A i ((X^(k i)) x) = 0 → x = 0

def IndependentPowers (D : Old V) (X : AddMonoid.End V) (n : ℕ) :=
  ∀ {I : Type} (s : Finset I) (k : I → ℕ), Set.InjOn k (s : Set I) →
    (∀ i ∈ s, k i ≤ n) → ∀ A : I → V →+ V, (∀ i ∈ s, Central D (A i)) →
    ∀ x, ∑ i ∈ s, A i ((X^(k i)) x) = 0 → ∀ i ∈ s, A i x = 0

theorem NoRecurrence.central {X : AddMonoid.End V} {n : ℕ} (h : NoRecurrence D X n) :
    NoCentral D X n :=
  fun d b {_} s k l A a => h d b s k l A (fun i hi => (a i hi).old)

section
variable {S : Hat.System} {D : Old (Space S)}
  {X : AddMonoid.End (Space S)} {n : ℕ}
  (hd : InAmbient (ambient S) D) (split : Events D)
  (keep : Preserves D X)
include hd split keep

theorem NoCentral.leading (h : NoCentral D X n) {d : ℕ} (b : d ≤ n)
    {I : Type} (s : Finset I) (k : I → ℕ) (l : ∀ j ∈ s, k j < d)
    {T : Space S →+ Space S} (t : Central D T)
    (A : I → Space S →+ Space S) (a : ∀ i ∈ s, Central D (A i)) (x : Space S)
    (e : T ((X^d) x) + ∑ j ∈ s, A j ((X^(k j)) x) = 0) :
    T x = 0 := by
  obtain ⟨G,g,r⟩ := t.regular hd split
  apply h d b s k l (fun j => G.comp (A j)) (fun j hj => g.comp (a j hj))
  have z := congrArg (T.comp G) e
  rw [map_add,map_sum,(T.comp G).map_zero,AddMonoidHom.comp_apply,r,
    ColumnMinimum.commute (power keep d) t.old] at z
  refine Eq.trans (congrArg (fun y => (X^d) (T x) + y) (Finset.sum_congr rfl ?_)) z
  intro j hj
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,t.comm G g.old,
    t.comm (A j) (a j hj).old,ColumnMinimum.commute (power keep _) t.old]

theorem NoCentral.independent (h : NoCentral D X n) : IndependentPowers D X n := by
  classical
  intro I s k
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro inj bound A a x e j hj
    obtain ⟨i,hi,maxi⟩ := Finset.exists_max_image s k ⟨j,hj⟩
    have sub := Finset.erase_subset i s
    have low (l : I) (hl : l ∈ s.erase i) : k l < k i :=
      lt_of_le_of_ne (maxi l (sub hl))
        (fun eq => (Finset.mem_erase.mp hl).1 (inj (sub hl) hi eq))
    have z := h.leading hd split keep (bound i hi) (s.erase i) k low (a i hi)
      A (fun l hl => a l (sub hl)) x ((Finset.add_sum_erase _ _ hi).trans e)
    by_cases eq : j = i
    · exact eq.symm ▸ z
    have e' : ∑ l ∈ s.erase i, A l ((X^(k l)) x) = 0 := by
      rw [← Finset.add_sum_erase _ _ hi,ColumnMinimum.commute (power keep _) (a i hi).old,
        z,(X^(k i)).map_zero,zero_add] at e
      exact e
    exact ih _ (Finset.erase_ssubset hi) (inj.mono sub)
      (fun l hl => bound l (sub hl)) A (fun l hl => a l (sub hl)) x e' j
      (Finset.mem_erase.mpr ⟨eq,hj⟩)

end
end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Central.regular
#print axioms Graviterra.CentralPartition.NoCentral.leading
#print axioms Graviterra.CentralPartition.NoCentral.independent
