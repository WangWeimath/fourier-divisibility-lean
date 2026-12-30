module

public import PaperLean.FiveCheck
public import PaperLean.WitnessOne
import PaperLean.CheckRows

/-!
# Verification of the 1500-dimensional system at five

Each inverse row checks all 1500 columns. The omitted rows are checked
in transposed order, including the extra six columns. The two digit
bounds and the terminal columns are also checked in the kernel.
-/

public section
namespace PaperLean.Five.System.Check

open Packed

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

private theorem inverseOnePart0 : Holds (inverseRow 1 1500 inverseOne) 0 192 :=
  check_rows 0 192

private theorem inverseOnePart1 : Holds (inverseRow 1 1500 inverseOne) 192 192 :=
  check_rows 192 192

private theorem inverseOnePart2 : Holds (inverseRow 1 1500 inverseOne) 384 192 :=
  check_rows 384 192

private theorem inverseOnePart3 : Holds (inverseRow 1 1500 inverseOne) 576 192 :=
  check_rows 576 192

private theorem inverseOnePart4 : Holds (inverseRow 1 1500 inverseOne) 768 192 :=
  check_rows 768 192

private theorem inverseOnePart5 : Holds (inverseRow 1 1500 inverseOne) 960 192 :=
  check_rows 960 192

private theorem inverseOnePart6 : Holds (inverseRow 1 1500 inverseOne) 1152 192 :=
  check_rows 1152 192

private theorem inverseOnePart7 : Holds (inverseRow 1 1500 inverseOne) 1344 156 :=
  check_rows 1344 156

private theorem omittedOnePart0 : Holds (omittedRow 1 1500 omittedOne) 0 192 :=
  check_rows 0 192

private theorem omittedOnePart1 : Holds (omittedRow 1 1500 omittedOne) 192 192 :=
  check_rows 192 192

private theorem omittedOnePart2 : Holds (omittedRow 1 1500 omittedOne) 384 192 :=
  check_rows 384 192

private theorem omittedOnePart3 : Holds (omittedRow 1 1500 omittedOne) 576 192 :=
  check_rows 576 192

private theorem omittedOnePart4 : Holds (omittedRow 1 1500 omittedOne) 768 192 :=
  check_rows 768 192

private theorem omittedOnePart5 : Holds (omittedRow 1 1500 omittedOne) 960 192 :=
  check_rows 960 192

private theorem omittedOnePart6 : Holds (omittedRow 1 1500 omittedOne) 1152 192 :=
  check_rows 1152 192

private theorem omittedOnePart7 : Holds (omittedRow 1 1500 omittedOne) 1344 162 :=
  check_rows 1344 162

theorem verifiedOne : Verified 1 1500 inverseOne omittedOne where
  inverse := inverseOnePart0.join (inverseOnePart1.join (
    inverseOnePart2.join (inverseOnePart3.join (
    inverseOnePart4.join (inverseOnePart5.join (
    inverseOnePart6.join (inverseOnePart7)))))))
  omitted := omittedOnePart0.join (omittedOnePart1.join (
    omittedOnePart2.join (omittedOnePart3.join (
    omittedOnePart4.join (omittedOnePart5.join (
    omittedOnePart6.join (omittedOnePart7)))))))
  terminal := of_check (by decide +kernel)
  b_bound := of_check (by decide +kernel)
  y_bound := of_check (by decide +kernel)

end PaperLean.Five.System.Check
