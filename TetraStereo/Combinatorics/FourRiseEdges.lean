import TetraStereo.Combinatorics.FourRiseCycle

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

namespace Chart
variable {r n : ℕ} (C : Chart r n)

/-- A row places signs at adjacent coordinates. The twisted word changes
    the relation only across the closing edge. -/
def signAt (j : Fin r) (b : Bool) : ZMod (C.p j) := if b then 1 else -1
def other (tw : Bool) (i : Fin r) (b : Bool) : Bool := if tw ∧ i = C.last then b else !b

def rowVec (tw : Bool) (i : Fin r) (b : Bool) (j : Fin r) : ZMod (C.p j) :=
  if j = i then C.signAt j b else
  if j = C.next i then C.signAt j (C.other tw i b) else 0

def site (tw : Bool) (i : Fin r) (b : Bool) : ZMod n :=
  (C.onto (C.rowVec tw i b)).choose

theorem coord (tw : Bool) (i : Fin r) (b : Bool) (j : Fin r) :
    C.π j (C.site tw i b) = C.rowVec tw i b j := (C.onto _).choose_spec j

theorem at_self (tw : Bool) (i : Fin r) (b : Bool) :
    C.π i (C.site tw i b) = C.signAt i b := by rw [coord,rowVec,if_pos rfl]

theorem at_next (tw : Bool) (i : Fin r) (b : Bool) :
    C.π (C.next i) (C.site tw i b) = C.signAt (C.next i) (C.other tw i b) := by
  rw [coord,rowVec,if_neg (C.next_ne i),if_pos rfl]

theorem nonzero (j : Fin r) (b : Bool) : C.signAt j b ≠ 0 := by
  cases b <;> simp [signAt,C.one_ne]

theorem block_site (tw : Bool) (i : Fin r) (b : Bool) :
    C.block i (C.site tw i b) := by
  intro j
  rw [coord,rowVec]
  split_ifs <;> simp_all only [C.nonzero,ne_eq,not_false_eq_true,true_or,or_true]
  tauto

def points (tw : Bool) := univ.image (fun z : Fin r × Bool => C.site tw z.1 z.2)
def word (tw : Bool) : ZMod n → Bool := fun s => decide (s ∈ C.points tw)

theorem mem (tw : Bool) (x : ZMod n) :
    C.word tw x = true ↔ ∃ i b, C.site tw i b = x := by
  simp [word,points]

theorem enabled (tw : Bool) (i : Fin r) (b : Bool) : C.word tw (C.site tw i b) = true :=
  (C.mem _ _).mpr ⟨i,b,rfl⟩

theorem size [NeZero n] (tw : Bool) : (ones (C.word tw)).card = 2*r := by
  have set : ones (C.word tw) = C.points tw := by ext; simp [ones,word]
  have inj' : Function.Injective (fun z : Fin r × Bool => C.site tw z.1 z.2) := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    change C.site tw i b = C.site tw j c at eq
    have a := C.block_site tw i b
    rw [eq] at a
    have t := C.disjoint a (C.block_site tw j c)
    subst j
    have same := congrArg (C.π i) eq
    rw [at_self,at_self] at same
    cases b <;> cases c
    · rfl
    · exact (C.signs i same.symm).elim
    · exact (C.signs i same).elim
    · rfl
  rw [set,points,card_image_of_injective _ inj',card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,mul_comm]

assert_kernel_only size

end Chart

end Rise

end
end TetraStereo.Four
