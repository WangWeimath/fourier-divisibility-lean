import PaperLean

/-!
# A height at level four

For p = 5, L = 4 and weight 2500 the polynomial degree is 2498.
The cutoff is 24 and the logarithmic Gauss norm is
6 · 24 · 25 / 2 − 2 · 24 = 1752.
Run `lake env lean examples/LevelFour.lean` from the repository root.
-/

open PaperLean PaperLean.Symbols PaperLean.Appendix

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def levelFour : Setup 4 5 := ordinary (by decide) (by decide)

example : symbolHeight levelFour 1 2498 24 = 1752 := by
  have h := Appendix.localarea levelFour 1 (κ := 2498) (a := 1) (t := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [Appendix.d, LevelIndex.rank, LevelIndex.index_four] at h
  exact h
