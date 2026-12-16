import TetraStereo.Combinatorics.FourCycle
import TetraStereo.Combinatorics.FourAverage

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

def gridPerm (a : ZMod n) (d : (ZMod n)ˣ) : Equiv.Perm (ZMod n) :=
  d.mulRight.trans (Equiv.addLeft a)

theorem induced (pn : p ∣ n) (a : ZMod n) (d : (ZMod n)ˣ) :
    ∃ b : Equiv.Perm (Fin p), ∀ s, residue pn (gridPerm a d s) = b (residue pn s) := by
  letI : NeZero p := ⟨(Nat.pos_of_dvd_of_pos pn (NeZero.pos n)).ne'⟩
  let e : Fin p ≃ ZMod p := {
    toFun := fun i => i.val
    invFun := fun i => ⟨i.val,i.val_lt⟩
    left_inv := fun i => Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
    right_inv := fun i => ZMod.natCast_zmod_val i }
  let r := ZMod.castHom pn (ZMod p)
  have red (s : ZMod n) : e (residue pn s) = r s := by
    change ((s.val % p : ℕ) : ZMod p) = _
    apply ZMod.val_injective p
    unfold r
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_mod]
  refine ⟨(e.trans (gridPerm (r a) (Units.map r.toMonoidHom d))).trans e.symm,?_⟩
  intro s
  apply e.injective
  simp only [Equiv.trans_apply,e.apply_symm_apply,red]
  change r (a+s*d.val) = r a + r s * r d.val
  rw [map_add,map_mul]

theorem channel_stable {P : ℕ → Prop} (s : System n P) (t : Tests P) :
    Stable (fun w => tape s w t) := by
  refine ⟨(channel s t).2,?_⟩
  intro a d u
  obtain ⟨b,hb⟩ := induced (s.valid _ t.property.1).2 a d
  obtain ⟨c,hc⟩ := induced (s.valid _ t.property.2.1).2 a d
  exact rename b c _ _ _ _ hb hc u

omit [NeZero n] in
theorem Stable.project {A B : Type} {f : (ZMod n → Bool) → A}
    (h : Stable f) (g : A → B) : Stable (fun w => g (f w)) :=
  ⟨fun x => congrArg g (h.blind x),fun a d x => congrArg g (h.affine a d x)⟩

theorem report_eq (eq : scans 4 w = scans 4 v) {f : (ZMod n → Bool) → Report}
    (h : FourSite raw f) (s : Stable f) : f w = f v := by
  have pair (g : Report → ℝ × ℝ) (hg : Both raw (fun w => g (f w))) :
      g (f w) = g (f v) :=
    Prod.ext (invariant_eq eq hg.1 (s.project (fun r => (g r).1)))
      (invariant_eq eq hg.2 (s.project (fun r => (g r).2)))
  obtain ⟨a,b,c,d,e,u,t⟩ := h
  have hw := invariant_eq eq a (s.project Report.weight)
  have hp := invariant_eq eq b (s.project Report.pairs)
  have hc := pair Report.cubes c
  have hd := pair Report.rowD d
  have he := pair Report.rowN e
  have hu := pair Report.colD u
  have ht := pair Report.colN t
  generalize f w = x at *
  generalize f v = y at *
  cases x; cases y
  simp_all only

theorem scans_determine_tape {P : ℕ → Prop} (s : System n P)
    (eq : scans 4 w = scans 4 v) : tape s w = tape s v := by
  funext t
  exact report_eq eq (channel s t).1 (channel_stable s t)

theorem simulate {A B : Type} {X : Type} (f : X → A) (g : X → B)
    (h : ∀ x y, f x = f y → g x = g y) [Nonempty X] :
    ∃ d : A → B, ∀ x, d (f x) = g x := by
  classical
  refine ⟨fun a => g (if e : ∃ x, f x = a then e.choose else Classical.arbitrary X),?_⟩
  intro x
  have q : ∃ u, f u = f x := ⟨x,rfl⟩
  dsimp only
  rw [dif_pos q]
  exact h _ _ q.choose_spec

/-- The same sharp guarantee with single-step, uniform-start affine scans only. -/
theorem sharp_scans {P : ℕ → Prop} (s : System n P) (e : ℕ) :
    Reads P e (scans (n := n) 4) ↔ Safe n P e := by
  refine ⟨required s,fun h => ?_⟩
  obtain ⟨d,good⟩ := decode s h
  obtain ⟨g,eq⟩ := simulate (scans 4) (tape s) (fun _ _ => scans_determine_tape s)
  refine ⟨d ∘ g,?_⟩
  intro p x u hp hx hu
  rw [Function.comp_apply,eq]
  exact good p x u hp hx hu

assert_kernel_only sharp_scans

end
end TetraStereo.Four
