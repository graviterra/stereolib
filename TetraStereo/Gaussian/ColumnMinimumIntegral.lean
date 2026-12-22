import TetraStereo.Gaussian.ColumnMinimumTrace
import TetraStereo.Gaussian.ColumnMinimumDiagram

/-!
# Graviterra — a unit gap for arbitrary invariant arithmetic targets

On a simple piece the minimum distance to the old diagram is integral
for every arithmetic target which is both invariant under old graphs
and stable under all linear endomorphisms over the larger field.
No assumption that all scalars have arithmetic graphs is needed here.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Hat ScalarTerms ColumnInvariant
variable {S : Hat.System} {I E : Type} [Fintype I] [Field E]
  {D : Old (Space S)} {P Q : Set (I → Space S)} {f : E →+* AddMonoid.End (Space S)}
  {B : Subfield E}

theorem integral_gap (hp : Named P) (hq : Named Q) (p : Stable f P) (q : Stable f Q) :
    ∃ n : ℕ, gap P Q = n := by
  have k : Stable f (P ∩ Q) := fun T ht x hx => ⟨p T ht x hx.1,q T ht x hx.2⟩
  let a := Module.finrank E (trace f hp)
  let b := Module.finrank E (trace f hq)
  let c := Module.finrank E (trace f (cap hp hq))
  have ea : rank P = (a : ℝ) := trace_rank hp p
  have eb : rank Q = (b : ℝ) := trace_rank hq q
  have ec : rank (P ∩ Q) = (c : ℝ) := trace_rank (cap hp hq) k
  have l := mono (cap hp hq) hp inter_subset_left
  have r := mono (cap hp hq) hq inter_subset_right
  rw [ea,ec] at l
  rw [eb,ec] at r
  have h : 2*c ≤ a+b := by
    have hl : c ≤ a := by exact_mod_cast l
    have hr : c ≤ b := by exact_mod_cast r
    omega
  refine ⟨a+b-2*c,?_⟩
  rw [gap,ea,eb,ec,Nat.cast_sub h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (lin : WithLinear D ℚ)
  (hs : Simple D) (cen : Center D f B)

include hd cl lin hs cen

theorem nearest_integral (hq : Named Q) (q : Stable f Q) (inv : Invariant D Q) :
    ∃ P, D.has P ∧ Invariant D P ∧ (∃ n : ℕ, gap P Q = n) ∧
      (∀ R, D.has R → gap P Q ≤ gap R Q) ∧
      (∀ R, D.has R → gap R Q ≤ gap P Q → R ⊆ P) := by
  let W := fun _ : Unit => Q
  let b := fun _ : Unit => (2 : ℝ)
  obtain ⟨P,hp,m,g,k⟩ := weighted hd cl lin 1 b W (fun _ => zero_le_two) (fun _ => hq)
  have h : Invariant D P := fun T ht => k T ht (fun _ => inv T ht)
  obtain ⟨_,_,rows⟩ := h.describe hd hs cen hp
  have e (R) : value 1 b W R = gap R Q - rank Q := by
    simp only [value,W,b,Fintype.sum_unique,one_mul,gap]
    ring
  refine ⟨P,hp,h,integral_gap (hd hp) hq rows.stable.extend_field q,?_,?_⟩
  · intro R hr
    have a := m R hr
    rwa [e,e,sub_le_sub_iff_right] at a
  intro R hr le
  apply g R hr
  rw [e,e,sub_le_sub_iff_right]
  exact le

theorem unit_threshold (hq : Named Q) (q : Stable f Q) (inv : Invariant D Q) :
    D.has Q ↔ ∃ P, D.has P ∧ gap P Q < 1 := by
  constructor
  · exact fun h => ⟨Q,h,((gap_zero hq hq).mpr rfl).trans_lt zero_lt_one⟩
  rintro ⟨R,hr,d⟩
  obtain ⟨P,hp,_,⟨n,e⟩,m,_⟩ := nearest_integral hd cl lin hs cen hq q inv
  have l : (n : ℝ) < 1 := e.symm.trans_lt ((m R hr).trans_lt d)
  have z : n < 1 := by exact_mod_cast l
  rw [show n = 0 by omega,Nat.cast_zero] at e
  exact (gap_zero (hd hp) hq).mp e ▸ hp

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.integral_gap
#print axioms Graviterra.ColumnMinimum.nearest_integral
#print axioms Graviterra.ColumnMinimum.unit_threshold
