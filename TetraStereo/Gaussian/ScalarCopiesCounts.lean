import TetraStereo.Gaussian.ScalarCopiesThree

/-!
# Graviterra — two unit tests recover all three multiplicities

The equations Xx=x and Xx=x+x completely determine every score in
this family. A single rank-one input is enough for each equation.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {S : Hat.System} {X Y : Space S →+ Space S}

def src (_ : Unit) : Bool := false
def dst (_ : Unit) : Bool := true

theorem equations :
    response (ScalarTerms.graph X) src dst src Y = {v : Unit → Space S | X (v ()) = Y (v ())} := by
  ext v
  constructor
  · rintro ⟨w,h,rfl⟩
    exact h.1.trans ((res_zero _ _ _ _).mp h.2 ())
  intro h
  exact ⟨ScalarLift.pair (v ()) (X (v ())),⟨rfl,(res_zero _ _ _ _).mpr (fun _ => h)⟩,rfl⟩

theorem equation_equal :
    score (ranked S) (ScalarTerms.graph X) src dst src X = 1 := by
  have h : rank (univ : Set (Unit → Space S)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [score,equations,show {v : Unit → Space S | X (v ()) = X (v ())} = univ by simp]
  simpa only [Fintype.card_unit,Nat.cast_one] using h

theorem equation_zero (sep : ∀ x, X x = Y x → x = 0) :
    score (ranked S) (ScalarTerms.graph X) src dst src Y = 0 := by
  have e : {v : Unit → Space S | X (v ()) = Y (v ())} = {0} := by
    ext v
    refine ⟨fun h => funext fun _ => sep _ h,?_⟩
    rintro rfl
    exact X.map_zero.trans Y.map_zero.symm
  rw [score,equations,e]
  exact (ranks S).empty

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)] {s t r w : Finset (Copies n)}
local notation "W" => V (Copies n) u hu
local notation "D" => shared n u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "U₀" => shear (Copies n) u hu
local notation "X₀" => tripleAction u hu s t

theorem no_coincidence {F : W →+ W} (h : (D).has (ScalarTerms.graph F))
    (x : W) (e : F x = U₀ x) : x = 0 := by
  apply (observed_gap u hu (inside_observed n u hu h)).invertible.1
  change F x - U₀ x = F 0 - U₀ 0
  rw [e,F.map_zero,(U₀).map_zero,sub_self,sub_self]

theorem doubling_probe (dis : Disjoint s t) :
    score T (ScalarTerms.graph (twice W)) src dst src X₀ = fraction t := by
  have a := twice_old (raw n u hu).linear
  have e (x : W) (h : twice W x = AddMonoidHom.id W x) : x = 0 :=
    (concrete n u hu s t dis).apart x h.symm
  rw [triple_score n u hu s t src dst src dis a,equation_zero e,equation_equal,
    equation_zero (no_coincidence n u hu a)]
  ring

theorem score_iff (dis : Disjoint s t) (dis' : Disjoint r w) :
    Agrees T D X₀ (tripleAction u hu r w) ↔ fraction s = fraction r ∧ fraction t = fraction w := by
  constructor
  · intro h
    have a := h ((D).full (I := Unit)) id id id
    have b := h (twice_old (raw n u hu).linear) src dst src
    rw [unit_probe n u hu s t dis,unit_probe n u hu r w dis'] at a
    rw [doubling_probe n u hu dis,doubling_probe n u hu dis'] at b
    exact ⟨a,b⟩
  rintro ⟨a,b⟩ I J K _ _ _ P hp i o k
  rw [triple_score n u hu s t i o k dis hp,triple_score n u hu r w i o k dis' hp,a,b]

#print axioms equations
#print axioms equation_equal
#print axioms equation_zero
#print axioms no_coincidence
#print axioms doubling_probe
#print axioms score_iff

end Graviterra.Gaussian.Cycle
end
