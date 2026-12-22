import TetraStereo.Gaussian.ColumnMinimumTrace

/-!
# Graviterra — extension of the recovered coefficient space

The same coordinate projection is free before and after extension.
Each elementary coordinate vector lifts already over the smaller
field. Their larger-field span therefore accounts for every column
over the larger field. No finiteness of the field extension is used.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Hat ColumnInvariant
variable {S : Hat.System} {I E : Type} [Fintype I] [Field E]
  {P : Set (I → Space S)} {f : E →+* AddMonoid.End (Space S)} {B : Subfield E}

def enlarge (B : Subfield E) (W : Submodule B (I → B)) : Submodule E (I → E) :=
  Submodule.span E ((fun a : I → B => fun i => (a i).val) '' (W : Set (I → B)))

theorem trace_extend (hp : Named P) (st : Stable (f.comp B.subtype) P) :
    trace f hp = enlarge B (trace (f.comp B.subtype) hp) := by
  classical
  let W := trace (f.comp B.subtype) hp
  have inc : enlarge B W ≤ trace f hp := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact ha
  refine le_antisymm ?_ inc
  intro a ha
  obtain ⟨s,fr⟩ := st.free (H := ambient S) hp
  choose b hb e using fun i : s => trace_onto hp st fr (Pi.single i 1)
  let z : I → E := ∑ i : s, a i.val • (fun k => (b i k).val)
  have hz : z ∈ enlarge B W := by
    apply Submodule.sum_mem
    intro i _
    exact (enlarge B W).smul_mem (a i.val) (Submodule.subset_span ⟨_,hb i,rfl⟩)
  have eq (j : s) : z j.val = a j.val := by
    unfold z
    rw [Finset.sum_apply,Fintype.sum_eq_single j]
    · rw [Pi.smul_apply,e j j,Pi.single_eq_same,Subfield.coe_one,smul_eq_mul,mul_one]
    intro i hi
    rw [Pi.smul_apply,e i j,Pi.single_eq_of_ne hi.symm,Subfield.coe_zero,smul_zero]
  have he := trace_injective hp f fr ((trace f hp).sub_mem (inc hz) ha)
    (fun j => sub_eq_zero.mpr (eq j))
  exact sub_eq_zero.mp he ▸ hz

theorem extend_dim (hp : Named P) (st : Stable (f.comp B.subtype) P) :
    Module.finrank E (enlarge B (trace (f.comp B.subtype) hp)) =
      Module.finrank B (trace (f.comp B.subtype) hp) := by
  obtain ⟨s,fr⟩ := st.free (H := ambient S) hp
  rw [← trace_extend hp st,trace_dim hp st.extend_field fr,trace_dim hp st fr]

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.trace_extend
#print axioms Graviterra.ColumnMinimum.extend_dim
