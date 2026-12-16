import TetraStereo.Combinatorics.UniversalMolMirrorPack
import TetraStereo.Combinatorics.UniversalMolMirrorRegister

/-!
# One polynomial fingerprint for pair-coloured spatial graphs

Use each ordered triple as an anonymous coordinate frame. In a frame,
keep a multiset of observations on ordered pairs, including their colour.
Compress twice, first within each frame, then across all frames. Each
compression keeps multiplicities. No graph automorphisms are input.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck
open Universal.Choice.Orbit.Fingerprint
noncomputable section
open HexagonStrip MolIdeal
variable {I : Type}

abbrev Paint (I : Type) := I → I → ℝ
abbrev Frame (I : Type) := I × I × I

def paired (c d : Paint I) (p q : I → V) : Prop :=
  ∃ σ : Equiv.Perm I, (∀ i j, c i j = d (σ i) (σ j)) ∧
    ∃ g, Michel.improper g ∧ ∀ i, g (p i) = q (σ i)

def orient (rev : Bool) (v : ℝ) := if rev then -v else v

def record (rev : Bool) (c : Paint I) (p : I → V) (u : Frame I) (e : I × I) : List ℝ :=
  let a := p u.1
  let b := p u.2.1
  let x := p u.2.2
  let i := p e.1
  let j := p e.2
  [c e.1 e.2, ‖i-a‖^2, ‖i-b‖^2, ‖i-x‖^2, orient rev (Three.vol a b x i),
    ‖j-a‖^2, ‖j-b‖^2, ‖j-x‖^2, orient rev (Three.vol a b x j)]

variable [Fintype I]

def card (rev : Bool) (c : Paint I) (p : I → V) (u : Frame I) : List ℝ :=
  let a := p u.1
  let b := p u.2.1
  let x := p u.2.2
  ‖a-b‖^2 :: ‖a-x‖^2 :: ‖b-x‖^2 :: pack 9 (record rev c p u)

def innerSize (n : ℕ) := width (n*n) 9 + 3

def signature (rev : Bool) (c : Paint I) (p : I → V) :=
  pack (innerSize (Fintype.card I)) (card rev c p)

def size (n : ℕ) := width (n*(n*n)) (innerSize n)

theorem card_length (rev : Bool) (c : Paint I) (p : I → V) (u : Frame I) :
    (card rev c p u).length = innerSize (Fintype.card I) := by
  simp [card,pack_length,Fintype.card_prod,innerSize]

theorem length (rev : Bool) (c : Paint I) (p : I → V) :
    (signature rev c p).length = size (Fintype.card I) := by
  rw [signature,pack_length,size]
  simp [Frame,Fintype.card_prod]

variable {c d : Paint I} {p q : I → V}

theorem forward (h : paired c d p q) :
    signature false c p = signature true d q := by
  obtain ⟨σ,l,g,iso,e⟩ := h
  apply invariant (σ.prodCongr (σ.prodCongr σ))
  rintro ⟨a,b,x⟩
  obtain ⟨ab,ax,bx⟩ := triangle_of_improper iso (e a) (e b) (e x)
  simp only [card,Equiv.prodCongr_apply,Prod.map,ab,ax,bx,List.cons.injEq,true_and]
  apply invariant (σ.prodCongr σ)
  rintro ⟨i,j⟩
  obtain ⟨ia,ib,ix,iv⟩ := reads_of_improper iso (e a) (e b) (e x) (e i)
  obtain ⟨ja,jb,jx,jv⟩ := reads_of_improper iso (e a) (e b) (e x) (e j)
  simp [record,orient,Prod.map,l,ia,ib,ix,iv,ja,jb,jx,jv]

theorem match_frame (h : signature false c p = signature true d q) (a b x : I) :
    ∃ A B X, Triangle (p a) (p b) (p x) (q A) (q B) (q X) ∧
      ∀ i j, ∃ u v, Reads (p a) (p b) (p x) (q A) (q B) (q X) (p i) (q u) ∧
        Reads (p a) (p b) (p x) (q A) (q B) (q X) (p j) (q v) ∧ c i j = d u v := by
  obtain ⟨⟨A,B,X⟩,eq⟩ := hit (card_length false c p) (card_length true d q) h (a,b,x)
  simp only [card,List.cons.injEq] at eq
  refine ⟨A,B,X,⟨eq.1,eq.2.1,eq.2.2.1⟩,fun i j => ?_⟩
  obtain ⟨⟨u,v⟩,e⟩ := hit (d := 9) (r := record false c p (a,b,x)) (s := record true d q (A,B,X))
    (fun _ => rfl) (fun _ => rfl) eq.2.2.2 (i,j)
  simp only [record,orient,Bool.false_eq_true,↓reduceIte,List.cons.injEq,and_true] at e
  obtain ⟨label,ia,ib,ix,iv,ja,jb,jx,jv⟩ := e
  exact ⟨u,v,⟨ia,ib,ix,by rw [iv,neg_neg]⟩,⟨ja,jb,jx,by rw [jv,neg_neg]⟩,label⟩

assert_kernel_only length
assert_kernel_only forward
assert_kernel_only match_frame

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck

