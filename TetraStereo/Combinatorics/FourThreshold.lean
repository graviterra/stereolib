import TetraStereo.Combinatorics.FourFamily
import TetraStereo.Combinatorics.FourOrbit

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Combinatorics.Universal.Recover Combinatorics.Universal.Recover.Intrinsic
open Combinatorics.Universal.Recover.Critical

/-- At every odd order, the entire record factors through the preceding even order. -/
theorem parity (h : Even k) :
    scans (k+1) w = scans (k+1) v ↔ scans k w = scans k v := by
  constructor
  · intro e; funext t
    exact congrFun e (⟨t.val,Nat.le_succ_of_le t.property.1,t.property.2⟩ : Offsets n (k+1))
  intro e; funext t
  have u := t.property.1
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := t.property.2
  exact congrFun e (⟨t.val,by omega,t.property.2⟩ : Offsets n k)

theorem second (i j : ZMod n) (u : ZMod n → Bool) :
    scan [i,j] u = (n:ℝ)*n - 2 * spread u (j-i).val := by
  have e (x y : Bool) : spin x * spin y = 1 - (2:ℝ) * (if x ≠ y then 1 else 0) := by
    cases x <;> cases y <;> norm_num [spin]
  have a : (n:ℝ)*n = ∑ _d : ZMod n, ∑ _a : ZMod n, (1:ℝ) := by simp [ZMod.card]
  rw [a,spread,scan]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (i*d)) (fun a =>
    if u a ≠ u (a+((j-i).val:ZMod n)*d) then (1:ℝ) else 0)]
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have r : x+i*d+(j-i)*d = x+j*d := by ring
  simp only [cons_prod,nil_prod,mul_one,step,e,ZMod.natCast_zmod_val,Equiv.coe_addRight,r]

theorem three_exact : scans 3 w = scans 3 v ↔ traffic w = traffic v := by
  rw [parity (k := 2) (by decide),traffic_iff]
  constructor
  · intro e
    funext t
    have h : scan [0,t] w = scan [0,t] v :=
      congrFun e (⟨[0,t],le_rfl,by exact ⟨1,rfl⟩⟩ : Offsets n 2)
    have eq (u : ZMod n → Bool) :
        scan [0,t] u = (n:ℝ)*n - 2 * spread u t := by
      rw [second,sub_zero]
      simp only [spread,ZMod.natCast_zmod_val]
    rw [eq,eq] at h
    exact_mod_cast (show (spread w t : ℝ) = spread v t by linarith)
  intro h
  funext t
  rcases t with ⟨xs,lt,even⟩
  change scan xs w = scan xs v
  match xs with
  | [] => simp only [scan,nil_prod]
  | [i] => exact False.elim (by obtain ⟨a,e⟩ := even; simp at e;omega)
  | [i,j] => rw [second,second,h]
  | _::_::_::_ => simp at lt; omega

def Invariants (n k : ℕ) := {f : Scalar n // Order raw k f ∧ Stable f}
def record (k : ℕ) (u : ZMod n → Bool) (i : Invariants n k) := i.val u

theorem complete_record : record k w = record k v ↔ scans k w = scans k v := by
  rw [equivalence]
  exact ⟨fun e f h t => congrFun e (⟨f,h,t⟩ : Invariants n k),
    fun h => funext fun i => h _ i.property.1 i.property.2⟩

theorem transfer {A B : Type} {P : ℕ → Prop} {e : ℕ} {f : (ZMod n → Bool) → A}
    {g : (ZMod n → Bool) → B} (sim : ∀ x y, f x = f y → g x = g y)
    (h : Reads P e g) : Reads P e f := by
  obtain ⟨d,eq⟩ := simulate f g sim
  obtain ⟨u,great⟩ := h
  refine ⟨u ∘ d,?_⟩
  intro p x z a b c
  rw [Function.comp_apply,eq]
  exact great p x z a b c

theorem exact_four {P : ℕ → Prop} (s : System n P) (e : ℕ) :
    Reads P e (record (n := n) 4) ↔ Safe n P e := by
  exact ⟨required s,fun h => transfer (fun _ _ => complete_record.mp) ((sharp_scans s e).mpr h)⟩

/-- Even access to *all* invariant scalar measurements of degree at most three
    fails on this infinite family. Fourth-order affine scans attain the full radius. -/
theorem necessary_four (m : ℕ) [NeZero m] :
    (¬ Reads label (204*m) (record (n := 210*(7*m)) 3)) ∧
    (∀ e, Reads label e (scans (n := 210*(7*m)) 4) ↔ e < 210*m) ∧
    (∀ e, Reads label e (id : (ZMod (210*(7*m)) → Bool) → _) ↔ e < 210*m) := by
  refine ⟨fun h => (beyond_history m).2 (transfer (fun _ _ e =>
    complete_record.mpr (three_exact.mpr e)) h),?_,?_⟩
  · intro e; rw [sharp_scans fourSystem,safe_iff]; omega
  intro e; rw [all_information];omega

assert_kernel_only parity
assert_kernel_only necessary_four
assert_kernel_only exact_four

end
end TetraStereo.Four
