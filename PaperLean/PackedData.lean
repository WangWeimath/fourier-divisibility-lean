module

public meta import Lean.Elab.Term

/-!
# Packed tables for exact matrix checks

Each pair of base-32 digits represents one nonnegative entry. Each
line is expanded into one natural number with 32 bits per entry, in
order of increasing significance. The elaborator supplies data only.
All identities involving the resulting natural numbers are proved in
the kernel. In particular a decoding error cannot certify a false
identity about a separately defined matrix.
-/

@[expose] public section
namespace PaperLean.Packed

/-- A binary tree allows access to a row in logarithmic depth. -/
inductive Table where
  | row (value : Nat)
  | pair (even odd : Table)

noncomputable def Table.get (d : Table) : Nat → Nat :=
  Table.rec (fun x _ => x) (fun _ _ l r k =>
    bif Nat.beq (Nat.mod k 2) 0 then l (Nat.div k 2) else r (Nat.div k 2)) d

open Lean Elab Term in
/-- Expand base-32 data to a literal tree. This macro produces no proofs. -/
elab "packed_rows% " data:str : term => do
  let mut rows : Array Expr := #[]
  for line in data.getString.splitOn "\n" do
    let bytes := line.trimAscii.toString.toUTF8
    if bytes.size == 0 then continue
    if bytes.size % 2 != 0 then throwError "Odd number of base-32 digits"
    let mut x := 0
    for j in [:bytes.size/2] do
      let mut a := 0
      for k in [:2] do
        let c := bytes[bytes.size-2-2*j+k]!.toNat
        unless (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 118) do
          throwError "Invalid digit in packed table"
        a := 32*a + (if c < 58 then c-48 else c-87)
      x := (x <<< 32) + a
    rows := rows.push (mkApp (mkConst ``Table.row) (mkRawNatLit x))
  if rows.isEmpty then throwError "Empty table"
  let count := rows.size.nextPowerOfTwo
  for _ in [rows.size:count] do
    rows := rows.push (mkApp (mkConst ``Table.row) (mkRawNatLit 0))
  for _ in [:count.log2] do
    let half := rows.size / 2
    let mut pairs := Array.emptyWithCapacity half
    for j in [:half] do
      pairs := pairs.push (mkApp2 (mkConst ``Table.pair) rows[j]! rows[j+half]!)
    rows := pairs
  return rows[0]!

end PaperLean.Packed
