import PaperLean.Common
import Lean.Elab.Command

/-!
# Small examples for the shared interfaces

Run this file with `lake env lean scripts/CommonAudit.lean`.
The examples check a rectangular product and reject altered
output and a carry bound that exceeds the packing budget.
-/

open PaperLean

namespace CommonExamples

def A : Matrix (Fin 2) (Fin 3) (ZMod 81) := !![1,80,7; 0,3,10]
def B : Matrix (Fin 3) (Fin 2) (ZMod 81) := !![8,4; 40,2; 5,13]
def D : Matrix (Fin 2) (Fin 2) (ZMod 81) := !![3,12; 8,55]

example : A*B = D :=
  Packed.checkProduct_sound A B D (b := 7) (w := 21) (by decide +kernel)

example : Packed.checkProduct A B !![3,12; 8,56] 7 21 = false := by decide +kernel

example : Packed.fits 81 1000000 7 21 = false := by decide +kernel

example : Packed.fits 81 108 7 21 = true := by decide +kernel
example : Packed.fits 81 104 7 21 = true := by decide +kernel
example : Packed.fits 625 1500 10 21 = true := by decide +kernel

example : Nonempty (Symbols.Frame 4 (Fin 1)) := by
  have h : Symbols.LevelIndex.rank 4 = 1 := by
    rw [Symbols.LevelIndex.rank, Symbols.LevelIndex.index_four]
  rw [← h]
  exact ⟨Symbols.LevelIndex.frame (dvd_refl 4)⟩

-- The unit limit uses oddness and specializes at p=3.
open Filter Topology

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

example {J : ℕ → ℕ} (hj : Symbols.Approach 3 1 atTop J)
    {u : ℤ_[3]} (hu : IsUnit u) :
    Tendsto (fun i => u^(2*J i+1)) atTop
      (𝓝 (LocalMatrix.chi (PadicInt.toZMod u))) := by
  simpa using Symbols.unit_limit (p := 3) (by decide) hj hu

-- Modulo 81, the witness 5 solves 18 B = 9 and 27 B = 9 · 6.
-- The exact solutions 1/2 and 3/2 retain the residues 5 and 6 modulo 9.
private noncomputable def low3 : Matrix (Fin 1) (Fin 1) ℤ_[3] := !![18]
private noncomputable def row3 : Matrix (Fin 1) (Fin 1) ℤ_[3] := !![27]

example :
    ∃ (D Y : Matrix (Fin 1) (Fin 1) ℤ_[3]), PadicWitness.Scaled low3 2 D ∧ Y*low3 = row3 ∧
      D.map (PadicInt.toZModPow 2) = !![5] ∧ Y.map (PadicInt.toZModPow 2) = !![6] := by
  have ha : low3.map (PadicInt.toZModPow (2+2)) = !![18] := by
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    simp [low3,map_ofNat]
  have hr : row3.map (PadicInt.toZModPow (2+2)) = !![27] := by
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    simp [row3,map_ofNat]
  have hb : (!![5] : Matrix (Fin 1) (Fin 1) (ZMod 81)).map (PadicWitness.reduce 3 2 2) =
      !![5] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [map_ofNat]
  have hy : (!![6] : Matrix (Fin 1) (Fin 1) (ZMod 81)).map (PadicWitness.reduce 3 2 2) =
      !![6] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [map_ofNat]
  rw [← hb,← hy]
  apply PadicWitness.simultaneous (m := 2) (by decide)
  · rw [ha]
    decide +kernel
  · rw [hr]
    decide +kernel

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

-- The argument also works at two, even for a nonunit determinant.
example :
    ∃ V : Matrix (Fin 1) (Fin 1) ℤ_[2],
      PadicWitness.Scaled !![6] 1
        (PadicWitness.liftMatrix (p := 2) (n := 2) !![1] + (2 : ℤ_[2]) • V) := by
  have h := PadicWitness.lift_inverse (p := 2) (e := 1) (m := 1)
    (A := (!![6] : Matrix (Fin 1) (Fin 1) ℤ_[2])) (B := !![1]) (by decide)
  simp only [pow_one,Nat.cast_ofNat] at h
  apply h
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply,map_ofNat]
  decide

end CommonExamples

open Lean in
run_cmd do
  let env ← getEnv
  for name in #[`PaperLean.WitnessOne,`PaperLean.WitnessTwo,`PaperLean.VerifyOne,`PaperLean.VerifyTwo] do
    if env.header.moduleNames.contains name then
      throwError "Unexpected certificate dependency {name}"
  logInfo "Checked the shared interface without the large finite witnesses"
