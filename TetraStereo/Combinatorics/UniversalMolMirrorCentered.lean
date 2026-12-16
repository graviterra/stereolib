import TetraStereo.Combinatorics.UniversalMolMirrorCenteredFrame
import TetraStereo.Combinatorics.UniversalMolMirrorReconstruct

/-!
# Pair-coloured spatial graphs with two variable anchors

The missing anchor is supplied by the centroid. Only actual ordered pairs
index either compression, giving an eighth-degree length polynomial.
The reference position participates only in geometric measurements.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Centered
open HexagonStrip MolIdeal Deck
noncomputable section
variable {I : Type}

def extra (c : Paint I) : Paint (Option I)
  | some i, some j => c i j
  | _, _ => 0

variable [Fintype I]

def row (rev : Bool) (c : Paint I) (p : I → V) (u e : I × I) : List ℝ :=
  record rev (extra c) (augment (center p) p) (none,some u.1,some u.2) (some e.1,some e.2)

def summary (rev : Bool) (c : Paint I) (p : I → V) (u : I × I) : List ℝ :=
  let a := center p
  let b := p u.1
  let x := p u.2
  ‖a-b‖^2 :: ‖a-x‖^2 :: ‖b-x‖^2 :: pack 9 (row rev c p u)

def signature (rev : Bool) (c : Paint I) (p : I → V) :=
  pack (innerSize (Fintype.card I)) (summary rev c p)

def size (n : ℕ) := width (n*n) (innerSize n)

theorem summary_length (rev : Bool) (c : Paint I) (p : I → V) (u : I × I) :
    (summary rev c p u).length = innerSize (Fintype.card I) := by
  simp [summary,pack_length,Fintype.card_prod,innerSize]

theorem length (rev : Bool) (c : Paint I) (p : I → V) :
    (signature rev c p).length = size (Fintype.card I) := by
  rw [signature,pack_length,size,Fintype.card_prod]

private theorem twice_width (m d : ℕ) :
    2 * width m d = 2*m + (d-1)*m*(m+1) := by
  have a : 2 ∣ m*(m+1) := by
    rcases (show 2 ∣ m ∨ 2 ∣ m+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  have b : 2 ∣ (d-1)*m*(m+1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right a _
  rw [Deck.width,Nat.mul_add,Nat.mul_div_cancel' b]

theorem size_eq (n : ℕ) : 2 * size n = 4*n^8 + 9*n^6 + 7*n^4 + 4*n^2 := by
  have inside : innerSize n = 4*n^4 + 5*n^2 + 3 := by
    apply mul_left_cancel₀ (show (2 : ℕ) ≠ 0 by decide)
    rw [innerSize,Nat.mul_add,twice_width]
    norm_num
    ring
  rw [size,twice_width,inside,show 4*n^4+5*n^2+3-1 = 4*n^4+5*n^2+2 by omega]
  ring

variable {c d : Paint I} {p q : I → V}

theorem forward (h : paired c d p q) :
    signature false c p = signature true d q := by
  obtain ⟨σ,l,g,iso,e⟩ := h
  apply invariant (σ.prodCongr σ)
  rintro ⟨b,x⟩
  letI : Nonempty I := ⟨b⟩
  have m := center_map σ iso.1 e
  obtain ⟨ab,ax,bx⟩ := triangle_of_improper iso m (e b) (e x)
  simp only [summary,Equiv.prodCongr_apply,Prod.map,ab,ax,bx,List.cons.injEq,true_and]
  apply invariant (σ.prodCongr σ)
  rintro ⟨i,j⟩
  obtain ⟨ia,ib,ix,iv⟩ := reads_of_improper iso m (e b) (e x) (e i)
  obtain ⟨ja,jb,jx,jv⟩ := reads_of_improper iso m (e b) (e x) (e j)
  simp [row,record,extra,augment,orient,Prod.map,l,ia,ib,ix,iv,ja,jb,jx,jv]

theorem match_frame (h : signature false c p = signature true d q) (b x : I) :
    ∃ B X, Triangle (center p) (p b) (p x) (center q) (q B) (q X) ∧
      ∀ i j, ∃ u v, Reads (center p) (p b) (p x) (center q) (q B) (q X) (p i) (q u) ∧
        Reads (center p) (p b) (p x) (center q) (q B) (q X) (p j) (q v) ∧ c i j = d u v := by
  obtain ⟨⟨B,X⟩,eq⟩ := hit (summary_length false c p) (summary_length true d q) h (b,x)
  simp only [summary,List.cons.injEq] at eq
  refine ⟨B,X,⟨eq.1,eq.2.1,eq.2.2.1⟩,fun i j => ?_⟩
  obtain ⟨⟨u,v⟩,e⟩ := hit (d := 9) (r := row false c p (b,x)) (s := row true d q (B,X))
    (fun _ => rfl) (fun _ => rfl) eq.2.2.2 (i,j)
  simp only [row,record,extra,augment,orient,Bool.false_eq_true,↓reduceIte,List.cons.injEq,
    and_true] at e
  obtain ⟨label,ia,ib,ix,iv,ja,jb,jx,jv⟩ := e
  exact ⟨u,v,⟨ia,ib,ix,by rw [iv,neg_neg]⟩,⟨ja,jb,jx,by rw [jv,neg_neg]⟩,label⟩

theorem signature_iff (ip : Function.Injective p) (iq : Function.Injective q) :
    signature false c p = signature true d q ↔ paired c d p q := by
  refine ⟨fun h => ?_,forward⟩
  rcases isEmpty_or_nonempty I with emp|non
  · exact ⟨Equiv.refl I,fun i => isEmptyElim i,Michel.reflection,Michel.reflection_improper,
      fun i => isEmptyElim i⟩
  obtain ⟨b,x,w⟩ := two_anchors (center p) p
  obtain ⟨B,X,t,m⟩ := match_frame h b x
  obtain ⟨g,iso,e⟩ := w _ _ _ t
  refine assemble ip iq iso (fun i j => ?_)
  obtain ⟨u,v,eu,ev,l⟩ := m i j
  exact ⟨u,v,(e _ _).mp eu,(e _ _).mp ev,l⟩

theorem direct_iff (ip : Function.Injective p) (iq : Function.Injective q) :
    signature false c p = signature false d q ↔ direct c d p q := by
  have h : paired d d q (Michel.reflection ∘ q) :=
    ⟨Equiv.refl I,fun _ _ => rfl,Michel.reflection,Michel.reflection_improper,fun _ => rfl⟩
  have ir := Michel.reflection_improper.1.injective.comp iq
  rw [forward h,signature_iff ip ir,← Deck.mirror_iff ip ir,← Deck.forward h,Deck.direct_iff ip iq]

assert_kernel_only length
assert_kernel_only size_eq
assert_kernel_only forward
assert_kernel_only match_frame
assert_kernel_only signature_iff
assert_kernel_only direct_iff

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Centered
