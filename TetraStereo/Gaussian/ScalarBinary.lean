import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Graviterra — the 168 binary frames

The indexing group is the group of linear automorphisms on the original
three binary coordinates. Its order follows from three independent
choices of columns, with no external enumeration.
-/

noncomputable section
namespace Graviterra.Gaussian.Binary

open Function
abbrev D := ZMod 2 × ZMod 2 × ZMod 2
abbrev Sym := D ≃ₗ[ZMod 2] D

def p : D := (1,0,0)
def q : D := (0,1,0)
def r : D := (0,0,1)

abbrev P := {x : D // x ≠ 0}
abbrev Q (a : P) := {x : D // x ∉ ({0,a.val} : Finset D)}
abbrev R (a : P) (b : Q a) := {x : D // x ∉ ({0,a.val,b.val,a.val+b.val} : Finset D)}
abbrev Triples := Σ a : P, Σ b : Q a, R a b

def columns (g : Sym) : Triples := by
  refine ⟨⟨g p,?_⟩,⟨g q,?_⟩,⟨g r,?_⟩⟩
  · exact (map_ne_zero_iff g g.injective).mpr (by decide)
  · simpa only [Finset.mem_insert,Finset.mem_singleton,map_eq_zero_iff g g.injective,
      g.injective.eq_iff] using (show ¬ (q = 0 ∨ q = p) by decide)
  · change g r ∉ ({0,g p,g q,g p+g q} : Finset D)
    rw [← map_add]
    simpa only [Finset.mem_insert,Finset.mem_singleton,map_eq_zero_iff g g.injective,
      g.injective.eq_iff] using (show ¬ (r = 0 ∨ r = p ∨ r = q ∨ r = p+q) by decide)

def applyColumns (s : Triples) : D →ₗ[ZMod 2] D where
  toFun x := x.1 • s.1.val + x.2.1 • s.2.1.val + x.2.2 • s.2.2.val
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' a x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_eq_mul,
      mul_smul,RingHom.id_apply]

theorem bit (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem cancel (x : D) : x+x = 0 := by
  rw [← two_smul (R := ZMod 2),show (2 : ZMod 2) = 0 by decide,zero_smul]

theorem recover {x y : D} (h : x+y = 0) : y = x :=
  add_left_cancel (h.trans (cancel x).symm)

theorem inj (s : Triples) : Injective (applyColumns s) := by
  have ha := s.1.property
  have hb := s.2.1.property
  have hc := s.2.2.property
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb hc
  have z : ∀ v, applyColumns s v = 0 → v = 0 := by
    rintro ⟨x,y,t⟩
    rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> rcases bit t with rfl|rfl
    all_goals simp only [applyColumns,LinearMap.coe_mk,AddHom.coe_mk,
      zero_smul,one_smul,add_zero,zero_add]
    · exact fun _ => rfl
    · exact fun h => (hc.1 h).elim
    · exact fun h => (hb.1 h).elim
    · exact fun h => (hc.2.2.1 (recover h)).elim
    · exact fun h => (ha h).elim
    · exact fun h => (hc.2.1 (recover h)).elim
    · exact fun h => (hb.2 (recover h)).elim
    exact fun h => (hc.2.2.2 (recover h)).elim
  intro v w e
  exact sub_eq_zero.mp (z _ (by rw [map_sub,e,sub_self]))

def fromTriple (s : Triples) : Sym :=
  LinearEquiv.ofBijective (applyColumns s) ⟨inj s,Finite.surjective_of_injective (inj s)⟩

lemma first_col (s : Triples) : fromTriple s p = s.1.val := by
  change (1 : ZMod 2) • s.1.val + (0 : ZMod 2) • s.2.1.val + (0 : ZMod 2) • s.2.2.val = _
  simp

lemma second_col (s : Triples) : fromTriple s q = s.2.1.val := by
  change (0 : ZMod 2) • s.1.val + (1 : ZMod 2) • s.2.1.val + (0 : ZMod 2) • s.2.2.val = _
  simp

lemma third_col (s : Triples) : fromTriple s r = s.2.2.val := by
  change (0 : ZMod 2) • s.1.val + (0 : ZMod 2) • s.2.1.val + (1 : ZMod 2) • s.2.2.val = _
  simp

lemma decompose (x : D) : x.1 • p + x.2.1 • q + x.2.2 • r = x := by
  rcases x with ⟨a,b,c⟩
  simp [p,q,r,Prod.smul_mk,smul_eq_mul]

def frameCode : Sym ≃ Triples where
  toFun := columns
  invFun := fromTriple
  left_inv g := by
    apply LinearEquiv.ext
    intro x
    change x.1 • g p + x.2.1 • g q + x.2.2 • g r = g x
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add,decompose]
  right_inv s := by
    have h (t : Triples) : t.1.val = s.1.val → t.2.1.val = s.2.1.val →
        t.2.2.val = s.2.2.val → t = s := by
      rcases s with ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
      rcases t with ⟨⟨a',ha'⟩,⟨b',hb'⟩,⟨c',hc'⟩⟩
      change a' = a → b' = b → c' = c → _
      rintro rfl rfl rfl
      rfl
    exact h _ (first_col s) (second_col s) (third_col s)

instance symFintype : Fintype Sym := Fintype.ofEquiv Triples frameCode.symm

theorem card_D : Fintype.card D = 8 := by
  simp [D,Fintype.card_prod,ZMod.card]

theorem cardP : Fintype.card P = 7 := by
  change Fintype.card {x : D // ¬ x = 0} = 7
  rw [Fintype.card_subtype_compl,card_D,Fintype.card_subtype_eq]

theorem cardQ (a : P) : Fintype.card (Q a) = 6 := by
  have h := a.property
  unfold Q
  rw [Fintype.card_subtype_compl,card_D,Fintype.card_coe]
  simp [Ne.symm h]

theorem cardR (a : P) (b : Q a) : Fintype.card (R a b) = 4 := by
  have ha := a.property
  have hb := b.property
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb
  have hn : a.val + b.val ≠ 0 := fun h => hb.2 (recover h)
  unfold R
  rw [Fintype.card_subtype_compl,card_D,Fintype.card_coe]
  simp [Ne.symm ha,Ne.symm hb.1,Ne.symm hb.2,Ne.symm hn,ha,hb.1]

theorem order : Fintype.card Sym = 168 := by
  rw [Fintype.card_congr frameCode]
  simp only [Triples,Fintype.card_sigma,cardR,Finset.sum_const,Finset.card_univ,
    cardQ,cardP,smul_eq_mul]

#print axioms frameCode
#print axioms order
#print axioms inj
#print axioms fromTriple

end Graviterra.Gaussian.Binary
end
