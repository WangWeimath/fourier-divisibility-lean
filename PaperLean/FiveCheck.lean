module

public import PaperLean.Packed
public import PaperLean.PackedData

/-!
# Natural number formulas for the two exceptional systems

The natural number entries use a factorial quotient, with the two
triangular cases handled separately. Each row check covers every
column of the product. For the extra and terminal blocks it suffices
to check congruences modulo 5 and 25, respectively.
-/

@[expose] public section
namespace PaperLean.Five.System.Check

open Packed

def factorial (n : Nat) : Nat := Nat.rec 1 (fun k x => Nat.mul (Nat.succ k) x) n

def choose (n k : Nat) : Nat := Nat.div (factorial n) (Nat.mul (factorial k) (factorial (Nat.sub n k)))

def repr5 (b : Nat) : Nat := Nat.mod (Nat.pow b 125) 625

def invDiff (b c : Nat) : Nat := Nat.mod (Nat.pow (Nat.sub (Nat.add 625 (repr5 b)) (repr5 c)) 499) 625

def sign5 (b c : Nat) : Nat :=
  let z := Nat.mod (Nat.sub (Nat.add 5 b) c) 5
  bif Nat.beq z 2 || Nat.beq z 3 then 624 else 1

def neg (i : Nat) : Nat := bif Nat.beq (Nat.mod i 2) 0 then 1 else 624

def coefficient (t i c j b : Nat) : Nat :=
  bif Nat.beq b c then 0
  else bif Nat.beq b 5 then
    bif Nat.ble i j then
      Nat.mul (Nat.mul (neg i) (choose j i)) (Nat.pow (repr5 c) (Nat.sub j i))
    else 0
  else bif Nat.beq c 5 then
    bif Nat.ble j i then
      Nat.mul (Nat.mul (neg (Nat.add t j)) (choose (Nat.sub (Nat.add t i) 1) (Nat.sub i j)))
        (Nat.pow (repr5 b) (Nat.sub i j))
    else 0
  else
    let l := Nat.add (Nat.add t j) i
    Nat.mul (Nat.mul (Nat.mul (sign5 b c) (choose (Nat.sub l 1) i)) (neg i))
      (Nat.pow (invDiff b c) l)

def mat (t i j : Nat) : Nat :=
  Nat.mod (coefficient t (Nat.div i 6) (Nat.mod i 6) (Nat.div j 6) (Nat.mod j 6)) 625

/-- Check one row of A B = 25 I. -/
noncomputable def inverseRow (t n : Nat) (b : Table) (i : Nat) : Bool :=
  compareRows 625 22 n (dot n (mat t i) b.get) (single i 25)

/-- Transposition leaves only 30 columns to check. The last six rows
of this product correspond to the extra block column of the system. -/
noncomputable def omittedRow (t n : Nat) (y : Table) (j : Nat) : Bool :=
  let x := dot n (fun i => mat t i j) y.get
  bif Nat.ble n j then
    compareRows 5 29 30 x (pack 30 (fun i => Nat.mod (mat t (Nat.add n i) j) 5))
  else
    compareRows 625 22 30 x (pack 30 (fun i => mat t (Nat.add n i) j))

noncomputable def terminalRow (n : Nat) (y : Table) (j : Nat) : Bool :=
  compareRows 25 27 30 (y.get (Nat.add (Nat.sub n 12) j)) 0

noncomputable def bounded (n : Nat) (x : Table) (j : Nat) : Bool := small n 10 (x.get j)

/-- All the computational input for one base certificate. -/
structure Verified (t n : Nat) (b y : Table) : Prop where
  inverse : Holds (inverseRow t n b) 0 n
  omitted : Holds (omittedRow t n y) 0 (n+6)
  terminal : Holds (terminalRow n y) 0 12
  b_bound : Holds (bounded n b) 0 n
  y_bound : Holds (bounded 30 y) 0 n

end PaperLean.Five.System.Check
