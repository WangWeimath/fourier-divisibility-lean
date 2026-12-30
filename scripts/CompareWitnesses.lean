import Lean

/-!
# Compare the two regenerated finite witnesses

From the repository root run `lake exe checkFive --emit`, then
`lake env lean --run scripts/CompareWitnesses.lean`. The proof library
checks the stored witnesses independently of this file.
-/

def main : IO Unit := do
  for name in ["WitnessOne.lean", "WitnessTwo.lean"] do
    let stored ← IO.FS.readBinFile (System.FilePath.mk "PaperLean" / name)
    let generated ← IO.FS.readBinFile (System.FilePath.mk ".lake" / "generated" / name)
    if stored.isEmpty || stored != generated then
      throw (IO.userError s!"Regenerated data differ from PaperLean/{name}")
    IO.println s!"MATCH {name} ({stored.size} bytes)"
