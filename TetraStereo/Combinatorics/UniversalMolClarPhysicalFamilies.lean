import TetraStereo.Combinatorics.UniversalMolClarPhysicalShadow
import TetraStereo.Combinatorics.UniversalMolClarPhysicalMultipartite

/-! # Conditional two-spin tomography does not save any X/X settings

For any family of pairs, full knowledge of each two-spin operator
conditional on every Z spectator word recovers all X/Z probabilities
after Z exactly when measuring only X/X at each pair succeeds.
The theorem is for the entire matching span of mixed states.
Individual pure-state comparisons can have larger complex contrast.
-/
namespace TetraStereo.Clar.Physical.Probe
open Finset Quantum Product Inertia Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {i j : Sites I} {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def Joint (A : Ens (Bits I) r) (B : Ens (Bits I) s) (i j : Sites I) :=
  ∀ z, read A (effect (setting (xmask i j) z)) = read B (effect (setting (xmask i j) z))

theorem real_zero (h : i ≠ j) (a : Supported A) (b : Supported B)
    (e : SameZ A B) (aa : Ranks.RealDensity A) (bb : Ranks.RealDensity B)
    (d : Joint A B i j) (z : Bits I) :
    shift A B i j z = 0 := by
  let t : Two := (false,false)
  have k : contrast A B (slice i j z (equator 1 t)) = 0 := by
    have e' := d (embed i j z t)
    have p := ordinary h (pad h z,t)
    have q : assemble h (pad h z,t) = embed i j z t :=
      (fixed_put_eq (pad_fixed h z) _ _)
    rw [q] at p
    have u : slice i j (pad h z).val (equator 1 t) = slice i j z (equator 1 t) := by
      funext x y
      rw [slice,slice,pad_eq h,pad_eq h]
      have f (x : Bits I) : fixed i j z x ↔ pad h z = pad h x := by
        rw [←pad_eq h]
        have g := pad_fixed h z
        exact ⟨fun v k a b => (v k a b).trans (g k a b),
          fun v k a b => (v k a b).trans (g k a b).symm⟩
      rw [f,f]
    rw [←u]
    exact sub_eq_zero.mpr ((congrArg (read A) p).trans (e'.trans (congrArg (read B) p).symm))
  rw [read_pair h z a b e,←(equator_povm (u := 1) (by simp)).flip t (false,true),
    crossed,if_pos (show t.1 = t.2 from rfl),shift,map_sub,aa,bb,map_div₀,map_one,map_ofNat] at k
  rw [shift]
  linear_combination 2*k

theorem conditional (h : i ≠ j) (a : Support.Drawn E A) (b : Support.Drawn E B)
    (e : SameZ A B) (d : Joint A B i j) (z : Bits I) (N : PairOp) :
    read (Ranks.realPart A) (slice i j z N) = read (Ranks.realPart B) (slice i j z N) := by
  have da := drawn (shadow a)
  have db := drawn (shadow b)
  have g : Joint (Ranks.realPart A) (Ranks.realPart B) i j :=
    fun x => (shadow_tables _ _ _).trans ((d x).trans (shadow_tables _ _ _).symm)
  have u := real_zero h da db (shadow_same e) (Ranks.real_realPart _) (Ranks.real_realPart _) g z
  apply sub_eq_zero.mp
  change contrast _ _ _ = 0
  rw [read_pair h z da db (shadow_same e),u,map_zero,zero_mul,zero_mul,zero_add]

variable {T : Type*}

def Family (E : I → I → Prop) (i j : T → Sites I) :=
  Supplement E (fun o : T × Bits I => effect (setting (xmask (i o.1) (j o.1)) o.2))

def Comprehensive (E : I → I → Prop) (i j : T → Sites I) :=
  Supplement E (fun o : T × Bits I × PairOp => slice (i o.1) (j o.1) o.2.1 o.2.2)

theorem family_iff {i j : T → Sites I} (h : ∀ t, i t ≠ j t) :
    Comprehensive E i j ↔ Family E i j := by
  constructor
  · intro ok r s A B a ma b mb e d x y
    have g := ok _ _ _ _ (shadow a) ((shadow_mass A).trans ma)
      (shadow b) ((shadow_mass B).trans mb) (shadow_same e)
      (fun o => conditional (h o.1) a b e (fun z => d (o.1,z)) o.2.1 o.2.2)
    exact (shadow_tables _ x y).symm.trans ((g x y).trans (shadow_tables _ x y))
  intro ok r s A B a ma b mb e d
  apply ok _ _ A B a ma b mb e
  rintro ⟨t,x⟩
  obtain ⟨⟨z,u⟩,rfl⟩ := (assemble (h t)).surjective x
  have p := ordinary (h t) (z,u)
  exact (congrArg (read A) p).symm.trans ((d (t,z.val,equator 1 u)).trans
    (congrArg (read B) p))

theorem single_pair (h : i ≠ j) :
    Comprehensive E (fun _ : Unit => i) (fun _ => j) ↔ SufficientPair E i j := by
  rw [family_iff (fun _ => h)]
  exact ⟨fun d r s A B a ma b mb e k => d r s A B a ma b mb e (fun o => k o.2),
    fun d r s A B a ma b mb e k => d r s A B a ma b mb e (fun x => k ((),x))⟩

theorem multipartite {P Q R S : Drawing E} (loss : SingleLoss (duo P Q) (duo R S))
    (h : i ≠ j) :
    Comprehensive E (fun _ : Unit => i) (fun _ => j) ↔ joined P Q i j ∧ ¬Cluster P Q R S i j :=
  (single_pair h).trans (pair_iff loss h)

assert_kernel_only real_zero
assert_kernel_only conditional
assert_kernel_only family_iff
assert_kernel_only single_pair
assert_kernel_only multipartite
end
end TetraStereo.Clar.Physical.Probe
