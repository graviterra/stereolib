import TetraStereo.Combinatorics.UniversalContactSolve
import TetraStereo.Combinatorics.UniversalContactCartesian
import TetraStereo.Combinatorics.UniversalStereo

/-!
# Expressing a fan in the common stereochemical language

All input bands are squared distances. A dot product of a displacement
with itself records such a band without introducing square roots or
any bond labels. The three shared sites occur once, with exactly three
further constraints per listed tip and one per listed contact.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data

open HexagonStrip UniversalStereo Set

variable {J E I : Type} (D : Data J E)

private def squared (x y : I) (l u : ℚ) : Constraint I :=
  .dot x y x (.closed l u)

private theorem squared_iff (p : I → V) (x y : I) (l u : ℚ) :
    (squared x y l u).Holds p ↔ ‖p x-p y‖^2 ∈ Icc (l:ℝ) (u:ℝ) := by
  rw [squared,Constraint.Holds,real_inner_self_eq_norm_sq]
  rfl

/-- Place the fan constraints at the supplied indices of an ambient
system. No constraints are added on other indices. -/
def onSites (f : (Fin 3 ⊕ J) → I) : List (Constraint I) :=
  let a := f (.inl 0)
  let b := f (.inl 1)
  let c := f (.inl 2)
  let tip := fun x => f (.inr x)
  squared a b D.l D.L :: squared a c 1 1 :: squared b c 1 1 ::
    (D.xs.map (fun x => squared a (tip x) 1 1) ++
      (D.xs.map (fun x => squared b (tip x) 1 1) ++
        (D.xs.map (fun x => squared c (tip x) (D.k x) (D.k x)) ++
          D.es.map (fun e => squared (tip (D.i e)) (tip (D.j e)) (D.lo e) (D.hi e)))))

def constraints : List (Constraint (Fin 3 ⊕ J)) := D.onSites id

def atoms : List (Fin 3 ⊕ J) := [.inl 0,.inl 1,.inl 2] ++ D.xs.map Sum.inr

theorem onSites_length (f : (Fin 3 ⊕ J) → I) :
    (D.onSites f).length = 3 + 3*D.xs.length + D.es.length := by
  simp only [onSites,List.length_cons,List.length_append,List.length_map]
  omega

theorem constraints_length : D.constraints.length = 3 + 3*D.xs.length + D.es.length :=
  D.onSites_length id

/-- Equal tip parameters are the only possible source of coincidences
under the positivity hypotheses. A positive floor in either order
suffices for each such pair. -/
def Guard : Prop :=
  ∀ x y, x ≠ y → D.k x = D.k y → ∃ e ∈ D.es, 0 < D.lo e ∧
    ((D.i e = x ∧ D.j e = y) ∨ (D.i e = y ∧ D.j e = x))

variable {D}

theorem guard_of_injective (k : Function.Injective D.k) : D.Guard :=
  fun _ _ ne eq => (ne (k eq)).elim

theorem Listed.atoms (h : D.Listed) : ∀ x, x ∈ D.atoms := by
  rintro (x|x)
  · fin_cases x <;> simp [Data.atoms]
  simp [Data.atoms,h.2]

theorem onSites_iff (h : D.Listed) (f : (Fin 3 ⊕ J) → I) (p : I → V) :
    (∀ c ∈ D.onSites f, c.Holds p) ↔ p ∘ f ∈ D.region := by
  simp only [onSites,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    squared_iff,h.2,true_implies,Icc_self,mem_singleton_iff,Rat.cast_one]
  constructor
  · rintro ⟨ab,ac,bc,ax,bx,cx,contacts⟩
    exact ⟨⟨_,ab,fun x => ⟨rfl,ac,bc,ax x,bx x,cx x⟩⟩,contacts⟩
  rintro ⟨⟨s,hs,fit⟩,contacts⟩
  obtain ⟨v,_⟩ := List.exists_mem_of_ne_nil D.xs h.1
  obtain ⟨ab,ac,bc,_⟩ := fit v
  change ‖p (f (.inl 0))-p (f (.inl 1))‖^2 = s at ab
  rw [← ab] at hs
  exact ⟨hs,ac,bc,fun x => (fit x).2.2.2.1,fun x => (fit x).2.2.2.2.1,
    fun x => (fit x).2.2.2.2.2,contacts⟩

theorem realizes_iff (h : D.Listed) (p : (Fin 3 ⊕ J) → V) :
    Realizes D.constraints p ↔ Function.Injective p ∧ p ∈ D.region :=
  and_congr_right' (onSites_iff h id p)

theorem Guard.injective (g : D.Guard) (h : D.Listed) (v : D.Valid)
    {p : (Fin 3 ⊕ J) → V} (hp : p ∈ D.region) : Function.Injective p := by
  letI := h.inhabited
  apply (hp.1.injective_iff v.pos v.hK).mpr
  intro x y ne same eq
  obtain ⟨e,mem,positive,order⟩ := g x y ne (Rat.cast_injective same)
  have pos : (0:ℝ) < D.lo e := by exact_mod_cast positive
  have gap := pos.trans_le (hp.2 e mem).1
  rcases order with ⟨a,b⟩|⟨a,b⟩ <;> simp [sepSq,a,b,eq] at gap

theorem Guard.realizes_iff (g : D.Guard) (h : D.Listed) (v : D.Valid)
    (p : (Fin 3 ⊕ J) → V) : Realizes D.constraints p ↔ p ∈ D.region :=
  (Data.realizes_iff h p).trans ⟨And.right,fun hp => ⟨g.injective h v hp,hp⟩⟩

assert_kernel_only onSites_length
assert_kernel_only constraints_length
assert_kernel_only onSites_iff
assert_kernel_only realizes_iff
assert_kernel_only Guard.injective
assert_kernel_only Guard.realizes_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
