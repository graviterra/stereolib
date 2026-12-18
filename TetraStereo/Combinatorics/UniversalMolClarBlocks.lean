import TetraStereo.Combinatorics.UniversalMolClarPivots

/-! # Small independent reductions for a large triangular minor

These append rules let each kernel check inspect only one block of
rows or inputs. The equations are exact, without hashing.
-/
namespace TetraStereo.Clar.Masks
variable {n : ℕ} {L R : List Row} {A P Q : List ℕ}

def block (n : ℕ) (L R : List Row) : Bool :=
  triangular n L && L.all fun r => R.all fun s => s.1 &&& r.2 != 0

theorem join (b : block n L R = true) (r : triangular n R = true) :
    triangular n (L ++ R) = true := by
  induction L with
  | nil => exact r
  | cons u L ih =>
    simp only [block,triangular,List.all_cons,Bool.and_eq_true] at b
    have k := ih (by rw [block,Bool.and_eq_true];exact ⟨b.1.2,b.2.2⟩)
    rw [List.cons_append,triangular,List.all_append]
    simp only [Bool.and_eq_true] at *
    exact ⟨⟨b.1.1.1,⟨b.1.1.2,b.2.1⟩⟩,k⟩

theorem merge (p : genuine A L = true) (q : genuine A R = true) :
    genuine A (L ++ R) = true := by
  rw [genuine,List.all_append]
  rw [Bool.and_eq_true];exact ⟨p,q⟩

def rectangle (P A : List ℕ) (L : List Row) : Bool :=
  P.all fun p => A.all fun q => L.any fun s => s.1 == (p ||| q)

theorem more (p : rectangle P A L = true) (q : rectangle Q A L = true) :
    rectangle (P ++ Q) A L = true := by
  rw [rectangle,List.all_append]
  rw [Bool.and_eq_true];exact ⟨p,q⟩

theorem done (p : rectangle A A L = true) : complete A L = true := p

assert_kernel_only join
assert_kernel_only merge
assert_kernel_only more
end TetraStereo.Clar.Masks
