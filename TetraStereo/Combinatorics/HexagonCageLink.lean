import TetraStereo.Combinatorics.HexagonCageTest
import TetraStereo.Combinatorics.HexagonFrameTwo
import TetraStereo.Combinatorics.HexagonFrameThree

/-!
# Ordered certificates for links in a cover of six-cycles

The common path in a two-edge link is A-X-B. In a three-edge
link it is X-A-U-C. No labels on a cycle are identified.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonFrame

structure Ring (I : Type) where
  x : I
  a : I
  u : I
  c : I
  z : I
  b : I
  deriving DecidableEq

inductive Link (I : Type) where
  | two (r : Ring I) (w d y : I)
  | three (r : Ring I) (w y : I)
  deriving DecidableEq

variable {I : Type}

def Ring.sites (r : Ring I) : List I := [r.x,r.a,r.u,r.c,r.z,r.b]

def Link.src : Link I → Ring I
  | .two r _ _ _ | .three r _ _ => r

def Link.dst : Link I → Ring I
  | .two r w d y => ⟨r.x,r.a,w,d,y,r.b⟩
  | .three r w y => ⟨r.x,r.a,r.u,r.c,y,w⟩

variable (G : I → I → Prop)

structure Cycle (r : Ring I) : Prop where
  xa : G r.x r.a
  au : G r.a r.u
  uc : G r.u r.c
  cz : G r.c r.z
  zb : G r.z r.b
  bx : G r.b r.x
  nodup : r.sites.Nodup

def Legal (l : Link I) : Prop :=
  Cycle G l.src ∧ Cycle G l.dst ∧
    match l with
    | .two r w _ y => r.u ≠ w ∧ r.z ≠ y
    | .three r w y => r.b ≠ w ∧ r.z ≠ y

def Third (r : Ring I) : Prop :=
  ∃ w y, G r.x w ∧ G w y ∧ G r.c y ∧
    r.a ≠ w ∧ r.b ≠ w ∧ r.u ≠ y ∧ r.z ≠ y ∧ y ≠ r.x ∧ r.c ≠ w

end TetraStereo.Combinatorics.HexagonCage
