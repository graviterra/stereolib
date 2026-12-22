import TetraStereo.Gaussian.CentralPartitionAxes
import TetraStereo.Gaussian.ColumnInvariantRank

/-!
# Graviterra — independent-column bound without simple pieces

Project a one-lane contact onto one nonzero entry. Every independent
coordinate axis of that image lies in the old label. Rank-nullity pays
for its copies one at a time. No integrality of ranks is assumed.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V I : Type} [AddCommGroup V] {D : Old V} {P Q : Set (I → V)}
  {g : I → V →+ V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  [Fintype I] (T : Ranks H)

include T in
theorem axis_rank {A : Set (Unit → V)} (ha : H.alg.has A) (hp : H.alg.has P)
    (mem : ∀ i : I, ∀ y ∈ A, ColumnInvariant.axis i (y ()) ∈ P) :
    (Fintype.card I : ℝ) * S.G.d A ≤ S.G.d P := by
  classical
  suffices ∀ s : Finset I, ∀ R : Set (I → V), H.alg.has R →
      (∀ i ∈ s, ∀ y ∈ A, ColumnInvariant.axis i (y ()) ∈ R) →
      (s.card : ℝ) * S.G.d A ≤ S.G.d R from
    this Finset.univ P hp (fun i _ => mem i)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro R hr _
    rw [Finset.card_empty,Nat.cast_zero,zero_mul]
    exact nonneg T hr
  | @insert i s hi ih =>
    intro R hr m
    let r := fun _ : Unit => i
    have h := select_has H.alg r
    have b : S.G.d A ≤ S.G.d (select r '' R) := by
      apply mono T ha (image_has h hr)
      intro y hy
      refine ⟨_,m i (Finset.mem_insert_self ..) y hy,?_⟩
      funext u
      change ColumnInvariant.axis i (y ()) i = y u
      simp [ColumnInvariant.axis_apply]
    have z := ih _ (part_has h hr) (by
      intro j hj y hy
      refine ⟨m j (Finset.mem_insert_of_mem hj) y hy,?_⟩
      funext u
      change ColumnInvariant.axis j (y ()) i = 0
      rw [ColumnInvariant.axis_apply,if_neg (show i ≠ j from fun e => hi (e.symm ▸ hj))])
    rw [nullity T h hr,Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add b z

variable [Module ℚ V] (lin : WithLinear D ℚ) (hd : InAmbient H D)
  (split : Events D)
  (keep : ∀ i, ∀ y ∈ P, g i ∘ y ∈ P)
  (hp : D.has P) (inv : ColumnInvariant.Invariant D P)
include T lin hd split keep hp inv

theorem Isolated.bound (h : Isolated D g) (r : I) (inj : Injective (g r))
    (hq : H.alg.has Q) (inside : Q ⊆ P)
    (column : ∀ v ∈ Q, ∃ x : V, ∀ i, g i x = v i) :
    (Fintype.card I : ℝ) * S.G.d Q ≤ S.G.d P := by
    let k := fun _ : Unit => r
    have eq : S.G.d Q = S.G.d (select k '' Q) := by
      apply select_rank T hq
      intro v hv z
      obtain ⟨x,a'⟩ := column _ hv
      have u : x = 0 := inj
        ((a' r).trans ((congrFun z ()).trans (g r).map_zero.symm))
      exact funext fun i => (a' i).symm.trans ((congrArg (g i) u).trans (g i).map_zero)
    rw [eq]
    apply axis_rank T (image_has (select_has H.alg k) hq) (hd hp)
    rintro i _ ⟨v,hv,rfl⟩
    obtain ⟨x,e⟩ := column _ hv
    have hx : (fun j => g j x) ∈ P := (funext e).symm ▸ inside hv
    change ColumnInvariant.axis i (v r) ∈ P
    rw [← e r,ColumnInvariant.axis_map]
    exact keep r _ (h.axes lin hd split keep hp inv hx i)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.axis_rank
#print axioms Graviterra.CentralPartition.Isolated.bound
