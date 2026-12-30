module

public import PaperLean.Packed
public meta import Lean.Elab.Term

/-!
# Kernel reduction in small groups of rows

The interval is divided into disjoint halves. Checking the leaves
separately bounds the size of the kernel's reduction cache. The proof
term only uses Holds.join, of_check and proofs by kernel reduction.
-/

public section
namespace PaperLean.Packed

open Lean

syntax "check_rows " num num : term

macro_rules
  | `(check_rows $start:num $size:num) => do
    let n := size.getNat
    if n ≤ 12 then
      `(of_check (k := $start) (n := $size) (by decide +kernel))
    else
      let left := Syntax.mkNumLit (toString (n/2))
      let right := Syntax.mkNumLit (toString (n-n/2))
      let mid := Syntax.mkNumLit (toString (start.getNat+n/2))
      `(Holds.join (k := $start) (a := $left) (b := $right)
        (check_rows $start $left) (check_rows $mid $right))

end PaperLean.Packed
