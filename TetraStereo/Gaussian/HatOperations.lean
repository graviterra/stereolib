import TetraStereo.Gaussian.HatReadout
import TetraStereo.Gaussian.HatEnd
import TetraStereo.Gaussian.ScalarWitness

/-!
# Graviterra — the finite arithmetic behind the table operations

We show that substitutions, existential projections, addition, operator
graphs and rational scalar graphs are literal arithmetic hats. Sequences
of ordinary integers act on every hat, including every graph.
-/

noncomputable section
namespace Graviterra.Hat

open Function Set ScalarWitness
open scoped Topology

variable {S : System} {I J : Type}

def substMap (S : System) (a : I → Option J) : Maps S J I := fun _ =>
  { toFun := fun v => plug v 0 ∘ a
    map_zero' := by ext i; cases he : a i <;> simp [he,plug]
    map_add' := by intros; ext i; cases he : a i <;> simp [he,plug] }

lemma subst_ok (S : System) (a : I → Option J) :
    Compatible (substMap S a) (fun v => plug v 0 ∘ a) := by
  intro f
  ext i
  change plug (vector S J f) 0 (a i) = realize S (fun n w => plug (f n w) 0 (a i))
  cases a i with
  | none => exact (map_zero (realize S)).symm
  | some _ => rfl

lemma named_sub [Fintype I] [Fintype J] (a : I → Option J) {P : Set (I → Space S)}
    (h : Named P) : Named {v : J → Space S | plug v 0 ∘ a ∈ P} := by
  obtain ⟨Q,rfl⟩ := h
  exact ⟨_,hat_pull _ (subst_ok S a) Q⟩

lemma named_drop {P : Set (Option I → Space S)} (h : Named P) :
    Named {u | ∃ v, plug u v ∈ P} := by
  obtain ⟨Q,rfl⟩ := h
  refine ⟨_,(hat_push _ (reindex_ok S some) Q).trans ?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have he : plug (y ∘ some) (y none) = y := by ext i; cases i <;> rfl
    exact ⟨_,he.symm ▸ hy⟩
  rintro ⟨v,hv⟩
  exact ⟨plug x v,hv,rfl⟩

lemma named_cap [Fintype I] {P Q : Set (I → Space S)} (hp : Named P) (hq : Named Q) :
    Named (P ∩ Q) := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  exact ⟨_,hat_inf A B⟩

lemma flip_le [Fintype I] [Fintype J] {P : Set (I ⊕ J → Space S)} (hp : Named P) :
    Named {u : J ⊕ I → Space S | u ∘ Sum.swap ∈ P} ∧
    rank {u : J ⊕ I → Space S | u ∘ Sum.swap ∈ P} ≤ rank P := by
  obtain ⟨A,rfl⟩ := hp
  let B := push (reindex S (@Sum.swap J I)) A
  have he : hat B = {u : J ⊕ I → Space S | u ∘ Sum.swap ∈ hat A} := by
    rw [show B = _ from rfl,hat_push _ (reindex_ok S Sum.swap)]
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      have h : v ∘ Sum.swap ∘ Sum.swap = v := by ext i; cases i <;> rfl
      change v ∘ Sum.swap ∘ Sum.swap ∈ hat A
      rwa [h]
    intro hu
    exact ⟨u ∘ Sum.swap,hu,by ext i; cases i <;> rfl⟩
  refine ⟨⟨B,he⟩,?_⟩
  rw [← he,rank_hat,rank_hat]
  exact push_le _ _

lemma flip_rank [Fintype I] [Fintype J] {P : Set (I ⊕ J → Space S)} (hp : Named P) :
    rank P = rank {u : J ⊕ I → Space S | u ∘ Sum.swap ∈ P} := by
  obtain ⟨hQ,h₁⟩ := flip_le hp
  have h₂ := (flip_le hQ).2
  have he : {v : I ⊕ J → Space S | (v ∘ Sum.swap) ∘ Sum.swap ∈ P} = P := by
    ext v
    have e : (v ∘ Sum.swap) ∘ Sum.swap = v := by ext i; cases i <;> rfl
    simp only [mem_setOf_eq,e]
  simp only [mem_setOf_eq,he] at h₂
  exact le_antisymm h₂ h₁

def difference (S : System) (F G : Operators S) : Maps S Bool Unit := fun n =>
  { toFun := fun x _ => F n (x false) - G n (x true)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_sub_add_comm] }

lemma difference_ok (S : System) (F G : Operators S) :
    Compatible (difference S F G)
      (fun x _ => liftEnd S F (x false) - liftEnd S G (x true)) := by
  intro f
  ext
  exact (map_sub (realize S) (fun n w => F n (f n w false)) (fun n w => G n (f n w true))).symm

lemma named_equation (S : System) (F G : Operators S) :
    Named {u : Bool → Space S | liftEnd S F (u false) = liftEnd S G (u true)} := by
  refine ⟨_,(hat_pull _ (difference_ok S F G) ⊥).trans ?_⟩
  rw [hat_bot]
  ext u
  simp [funext_iff,sub_eq_zero]

lemma named_graph (S : System) (T : Operators S) :
    Named {u : Bool → Space S | liftEnd S T (u false) = u true} := by
  simpa only [map_one, AddMonoid.End.one_apply] using named_equation S T 1

lemma named_diag (S : System) : Named {u : Bool → Space S | u false = u true} := by
  simpa only [map_one, AddMonoid.End.one_apply] using named_graph S 1

def addTest (S : System) : Maps S (Option Bool) Unit := fun _ =>
  { toFun := fun u _ => u (some false) + u (some true) - u none
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp only [Pi.add_apply]; rw [add_add_add_comm, add_sub_add_comm] }

lemma addTest_ok (S : System) : Compatible (addTest S)
    (fun u _ => u (some false) + u (some true) - u none) := by
  intro f
  ext
  let g := fun i n w => f n w i
  change realize S (g (some false)) + realize S (g (some true)) - realize S (g none) =
    realize S (g (some false) + g (some true) - g none)
  rw [map_sub,map_add]

lemma named_add (S : System) :
    Named {u : Option Bool → Space S | u (some false) + u (some true) = u none} := by
  refine ⟨_,(hat_pull _ (addTest_ok S) ⊥).trans ?_⟩
  rw [hat_bot]
  ext u
  simp [funext_iff,sub_eq_zero]

/-- A scalar sequence, as a ring homomorphism into the table center. -/
def scalarSeq (S : System) : (ℕ → ℤ) →+* AddMonoid.End (Space S) :=
  (liftEnd S).comp (Pi.ringHom (fun n =>
    (Int.castRingHom (AddMonoid.End (S.V n))).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) n)))

theorem scalarSeq_apply (S : System) (a : ℕ → ℤ) (f : Raw S) :
    scalarSeq S a (realize S f) = realize S (fun n w => a n • f n w) := rfl

lemma scalarSeq_const (S : System) (a : ℤ) (x : Space S) :
    scalarSeq S (fun _ => a) x = a • x := by
  obtain ⟨f,rfl⟩ := onto S x
  exact map_zsmul (realize S) a f

theorem scalarSeq_preserve (S : System) (a : ℕ → ℤ) {P : Set (I → Space S)}
    (h : Named P) (u : I → Space S) (hu : u ∈ P) : scalarSeq S a ∘ u ∈ P := by
  obtain ⟨Q,rfl⟩ := h
  obtain ⟨f,hf,rfl⟩ := hu
  exact ⟨fun n w => a n • f n w,fun n w => (Q n).zsmul_mem (hf n w) (a n),rfl⟩

theorem scalarSeq_commute (S : System) (a : ℕ → ℤ) {T : Space S → Space S}
    (h : Named {u : Bool → Space S | T (u false) = u true}) (x : Space S) :
    scalarSeq S a (T x) = T (scalarSeq S a x) :=
  Eq.symm (show T (scalarSeq S a x) = scalarSeq S a (T x) from
    scalarSeq_preserve S a h (fun b => cond b (T x) x) rfl)

theorem scalarSeq_graph (S : System) (a : ℕ → ℤ) :
    Named {u : Bool → Space S | scalarSeq S a (u false) = u true} :=
  named_graph S (fun n => (a n : AddMonoid.End (S.V n)))

theorem named_rat (S : System) [Module ℚ (Space S)] (q : ℚ) :
    Named {u : Bool → Space S | q • u false = u true} := by
  have he : {u : Bool → Space S | q • u false = u true} =
      {u | scalarSeq S (fun _ => q.num) (u false) =
        scalarSeq S (fun _ => (q.den : ℤ)) (u true)} := by
    ext u
    rw [mem_setOf_eq,mem_setOf_eq,scalarSeq_const,scalarSeq_const,← Int.cast_smul_eq_zsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [← (smul_right_injective _ hd).eq_iff,← mul_smul,Rat.den_mul_eq_num]
  rw [he]
  exact named_equation S (fun n => (q.num : AddMonoid.End (S.V n)))
    (fun n => ((q.den : ℤ) : AddMonoid.End (S.V n)))

#print axioms named_sub
#print axioms named_drop
#print axioms flip_rank
#print axioms named_graph
#print axioms named_add
#print axioms scalarSeq_preserve
#print axioms scalarSeq_commute
#print axioms named_rat

end Graviterra.Hat
