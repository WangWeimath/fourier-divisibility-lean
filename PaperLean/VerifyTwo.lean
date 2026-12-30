module

public import PaperLean.FiveCheck
public import PaperLean.WitnessTwo
import PaperLean.CheckRows

/-!
# Verification of the 1494-dimensional system at five

Each inverse row checks all 1494 columns. The omitted rows are checked
in transposed order, including the extra six columns. The two digit
bounds and the terminal columns are also checked in the kernel.
-/

public section
namespace PaperLean.Five.System.Check

open Packed

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

private theorem inverseTwoPart0 : Holds (inverseRow 2 1494 inverseTwo) 0 192 :=
  check_rows 0 192

private theorem inverseTwoPart1 : Holds (inverseRow 2 1494 inverseTwo) 192 192 :=
  check_rows 192 192

private theorem inverseTwoPart2 : Holds (inverseRow 2 1494 inverseTwo) 384 192 :=
  check_rows 384 192

private theorem inverseTwoPart3 : Holds (inverseRow 2 1494 inverseTwo) 576 192 :=
  check_rows 576 192

private theorem inverseTwoPart4 : Holds (inverseRow 2 1494 inverseTwo) 768 192 :=
  check_rows 768 192

private theorem inverseTwoPart5 : Holds (inverseRow 2 1494 inverseTwo) 960 192 :=
  check_rows 960 192

private theorem inverseTwoPart6 : Holds (inverseRow 2 1494 inverseTwo) 1152 192 :=
  check_rows 1152 192

private theorem inverseTwoPart7 : Holds (inverseRow 2 1494 inverseTwo) 1344 150 :=
  check_rows 1344 150

private theorem omittedTwoPart0 : Holds (omittedRow 2 1494 omittedTwo) 0 192 :=
  check_rows 0 192

private theorem omittedTwoPart1 : Holds (omittedRow 2 1494 omittedTwo) 192 192 :=
  check_rows 192 192

private theorem omittedTwoPart2 : Holds (omittedRow 2 1494 omittedTwo) 384 192 :=
  check_rows 384 192

private theorem omittedTwoPart3 : Holds (omittedRow 2 1494 omittedTwo) 576 192 :=
  check_rows 576 192

private theorem omittedTwoPart4 : Holds (omittedRow 2 1494 omittedTwo) 768 192 :=
  check_rows 768 192

private theorem omittedTwoPart5 : Holds (omittedRow 2 1494 omittedTwo) 960 192 :=
  check_rows 960 192

private theorem omittedTwoPart6 : Holds (omittedRow 2 1494 omittedTwo) 1152 192 :=
  check_rows 1152 192

private theorem omittedTwoPart7 : Holds (omittedRow 2 1494 omittedTwo) 1344 156 :=
  check_rows 1344 156

theorem verifiedTwo : Verified 2 1494 inverseTwo omittedTwo where
  inverse := inverseTwoPart0.join (inverseTwoPart1.join (
    inverseTwoPart2.join (inverseTwoPart3.join (
    inverseTwoPart4.join (inverseTwoPart5.join (
    inverseTwoPart6.join (inverseTwoPart7)))))))
  omitted := omittedTwoPart0.join (omittedTwoPart1.join (
    omittedTwoPart2.join (omittedTwoPart3.join (
    omittedTwoPart4.join (omittedTwoPart5.join (
    omittedTwoPart6.join (omittedTwoPart7)))))))
  terminal := of_check (by decide +kernel)
  b_bound := of_check (by decide +kernel)
  y_bound := of_check (by decide +kernel)

end PaperLean.Five.System.Check
