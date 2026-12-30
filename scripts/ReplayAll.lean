import Lean

/-!
# Serial kernel replay of the proof library

Build the project first. Run `lake env lean --run scripts/ReplayAll.lean`
from the project root. Passing one or more full module names
checks only those modules. Each worker exits before the next
module starts, releasing the imported environment.
-/

open Lean

private def modules : IO (Array String) := do
  let mut names := #[]
  for f in ← System.FilePath.readDir "PaperLean" do
    if f.path.extension == some "lean" then
      names := names.push ("PaperLean." ++ (f.fileName.dropEnd 5).toString)
  if names.isEmpty then throw (IO.userError "No source modules found")
  return (names.qsort (· < ·)).push "PaperLean"

private def replay (name : String) : IO Unit := do
  let result ← IO.Process.output {
    cmd := "lean"
    args := #["scripts/Replay.lean"]
    env := #[("PAPERLEAN_REPLAY", some name), ("LEAN_NUM_THREADS", some "1")]
  }
  if !result.stderr.isEmpty then IO.eprint result.stderr
  IO.print result.stdout
  let message := "Replayed " ++ name
  unless result.exitCode == 0 && (result.stdout.splitOn "\n").any (fun l => l.trimAscii.toString == message) do
    throw (IO.userError s!"Replay failed for {name} with exit code {result.exitCode}")

def main (args : List String) : IO Unit := do
  let inventory ← modules
  let selected := if args.isEmpty then inventory else args.toArray
  for name in selected do
    unless inventory.contains name do throw (IO.userError s!"Unknown library module {name}")
  for name in selected do
    IO.println s!"Checking {name}"
    (← IO.getStdout).flush
    replay name
  IO.println s!"Completed kernel replay for {selected.size} modules"
