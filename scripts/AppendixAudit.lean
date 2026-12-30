import PaperLean
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Check the public interface and audit foundational dependencies with
`lake env lean scripts/AppendixAudit.lean`. The executable CheckFive is not imported. -/

open PaperLean
open Module

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example (r n : ℕ) :
    finrank (ZMod 5) (LinearMap.ker (Local.coefficientBlocks 5 1 r n)) = 2*r*n := by
  exact Local.untwisted_nullity (by decide) r n

example (r n : ℕ) :
    finrank (ZMod 7) (LinearMap.ker (Local.coefficientBlocks 7 4 r n)) = r*5*n := by
  exact Local.quadratic_nullity (by decide) r n

open Matrix Polynomial

-- The connecting map detects the difference between elementary
-- factors p and p² even though both residue matrices vanish.
example : Connecting.Simple ((5 : ℤ_[5]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[5])) := by
  apply Connecting.simple_of_scaled_inverse (p := 5) (B := 1)
  simp

example : ¬ Connecting.Simple ((5 : ℤ_[5])^2 • (1 : Matrix (Fin 1) (Fin 1) ℤ_[5])) := by
  intro h
  have hz := h (fun _ => 1) ((5 : ℤ_[5]) • (fun _ => 1))
    (by rw [smul_mulVec, one_mulVec, pow_two, mul_smul]; simp)
    (by simp [map_ofNat, show (5 : ZMod 5) = 0 by decide])
  have he := congrFun hz (0 : Fin 1)
  simp [Connecting.red] at he

-- The short quadratic model for p=5 and d=3, on arbitrary polynomials
-- of degree ≤3. The four constant entries are 1,3,2,4 modulo 5.
private def M5 (i : ℕ) : ZMod 5 :=
  if i=0 then 1 else if i=1 then 3 else if i=2 then 2 else 4

example (f : Fin 4 → (ZMod 5)[X]) (hf : ∀ j, (f j).natDegree < 4)
    (hz : ∀ k : Fin 4, (∑ j, Quadratic.shortColumn 3 j.val k.val M5 (f j)) = 0) :
    f = 0 := by
  apply Quadratic.short_formula (d := 3) (by decide) (by decide) M5 (by decide) _ f hf hz
  intro i hi
  have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases he with rfl | rfl | rfl <;> decide


-- The same short map has an inverse, including on nonzero outputs.
example : Function.Surjective (Quadratic.shortMap (d := 3) (by decide) M5) := by
  refine (Quadratic.short_bijective (d := 3) (by decide) (by decide) M5 (by decide) ?_).2
  intro i hi
  have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases he with rfl | rfl | rfl <;> decide

-- Every filtered piece is carried isomorphically onto its counterpart.
example (s : ℕ) :
    let data := LocalMatrix.T_expansion (p := 5) (a := 1) (t := 2)
      (by decide) (by decide) (by decide) 1
    Nonempty (data.source s ≃ₗ[ZMod 5] data.target s) := by
  let data := LocalMatrix.T_expansion (p := 5) (a := 1) (t := 2)
    (by decide) (by decide) (by decide) 1
  exact ⟨data.filteredEquiv (by decide) (by decide) (by decide) s⟩

-- These two truncations have lengths 25 and 24. Neither example needs a
-- hypothesis about the kernel, the boundary map or the matrix entries.
example : (Untwisted.canonical 5 1 25 1).det.valuation = 50 :=
  (Untwisted.canonical_valuation (p := 5) (a := 1) (t := 1) 1
    (by decide) (by decide) (by decide)).2.1

example : (Untwisted.canonical 5 1 24 1).det.valuation = 48 :=
  (Untwisted.canonical_valuation (p := 5) (a := 1) (t := 2) 1
    (by decide) (by decide) (by decide)).2.1

-- Both low blocks have size 144. The exceptional height at five
-- does not affect either elementary divisor calculation.
example : (LocalMatrix.T 5 1 24 2).det.valuation = 48 :=
  (LocalMatrix.T_valuation (p := 5) (a := 1) (t := 2)
    (by decide) (by decide) (by decide) 1).2.1

example : (LocalMatrix.Tchi 5 1 24 2).det.valuation = 96 :=
  (LocalMatrix.Tchi_valuation (p := 5) (a := 1) (t := 2)
    (by decide) (by decide) (by decide) 1).2.1

example : (LocalMatrix.Tchi 7 1 49 1).det.valuation = 245 :=
  (LocalMatrix.Tchi_valuation (p := 7) (a := 1) (t := 1)
    (by decide) (by decide) (by decide) 1).2.1

-- One index in each of the last two layers, with arbitrary labels.
example (m l : Unit → Fin 1 × Option (ZMod 5)) :
    Truncation.Height (LocalMatrix.scaled (fun _ : Unit => 0)
      (LocalMatrix.full 23 (fun _ : Unit => 0) m l LocalMatrix.teich LocalMatrix.chi 3))
      23 1564 :=
  LocalMatrix.full_quadratic (p := 5) (a := 1) (t := 3)
    (by decide) (by decide) (by decide) (by decide) (fun _ : Unit => 0) m l

section CosetExamples
-- The nested sum and product indices require a larger instance search tree.
set_option synthInstance.maxSize 512

-- A complete polynomial degree range with the identity change of
-- basis. The two operators use integral representatives at level four.
example : Truncation.Height
    (LocalMatrix.cosetOperator 4 1 24 2498 (Reciprocal.lift (p := 5)) 1) 24 1752 :=
  LocalMatrix.coset_untwisted (p := 5) (r := 1) (L := 4) (a := 1) (t := 2) (κ := 2498)
    (B := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (LocalMatrix.identity_action _ _ _) (by simp)

example : Truncation.Height
    (LocalMatrix.cosetOperator 4 1 23 1247 (LocalMatrix.teich (p := 5)) 1) 23 1564 :=
  LocalMatrix.coset_quadratic (p := 5) (r := 1) (L := 4) (a := 1) (t := 3) (κ := 1247)
    (B := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (LocalMatrix.identity_action _ _ _) (by simp)

end CosetExamples

section SymbolExamples
open Symbols Appendix

private noncomputable def levelFour : Setup 4 5 := ordinary (by decide) (by decide)

-- These calculations use the actual double coset and the canonical
-- free orbit. No basis or change-of-basis matrix is supplied.
example : symbolHeight levelFour 1 2498 24 = 1752 := by
  have h := Appendix.localarea levelFour 1 (κ := 2498) (a := 1) (t := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [Appendix.d,LevelIndex.rank,LevelIndex.index_four] at h
  exact h

example (ψ : DirichletCharacter ℤ_[5] 4) : symbolHeight levelFour ψ 1247 23 = 1564 := by
  have h := Appendix.quadratic_area levelFour ψ (κ := 1247) (a := 1) (t := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [Appendix.d,LevelIndex.rank,LevelIndex.index_four] at h
  exact h

-- The exceptional theorem avoids enumerating the full operator.
example : ∃ m : ℕ, m ≤ 1874988 ∧
    symbolHeight levelFour 1 97656248 156250 = 73242656244 - m := by
  have h := Appendix.exceptional_area levelFour 1 (κ := 97656248) (a := 4) (t := 2)
    (by decide) (by decide) (by decide) (by decide)
  norm_num [Appendix.d,LevelIndex.rank,LevelIndex.index_four,Five.System.length] at h
  exact h

example (ψ : DirichletCharacter ℤ_[5] 4) : ∃ m : ℕ, m ≤ 1875000 ∧
    symbolHeight levelFour ψ 97656249 156251 = 73243593750 - m := by
  have h := Appendix.exceptional_area levelFour ψ (κ := 97656249) (a := 4) (t := 1)
    (by decide) (by decide) (by decide) (by decide)
  norm_num [Appendix.d,LevelIndex.rank,LevelIndex.index_four,Five.System.length] at h
  exact h

-- A sequence that satisfies both limiting conditions of Appendix B.
example : Symbols.Approach 5 1 Filter.atTop (fun i : ℕ => 5^i/2) :=
  Symbols.Approach.half_powers (by decide)

-- The three exceptional limiting weights all use the larger cutoff.
example : ∀ w : ℤ, Symbols.distance w ≤ 2 ↔ w=0 ∨ w=1 ∨ w=2 :=
  Symbols.exceptional_iff

-- The old part at p=5, κ=7 and s=3 lies just inside the strict range.
example (T : Matrix (Fin 2) (Fin 2) ℚ_[5]) :
    Transfer.G 3 (Transfer.old T ((5 : ℚ_[5])^8)).charpolyRev =
      Transfer.G 3 T.charpolyRev := by
  simpa only [one_smul] using Transfer.old_norm T (κ := 7) (s := 3) (u := 1)
    (z := (5 : ℚ_[5])^8) norm_one (Padic.norm_p_pow 8) (by decide)

-- The two limits have different low blocks in weight two.
open Filter Topology

example {J : ℕ → ℕ} (hJ : Approach 5 0 atTop J) :
    ∀ᶠ i in atTop, symbolHeight levelFour 1 (weightIndex 5 2 0 (J i)) 7 =
      symbolHeight levelFour 1 0 7 + symbolHeight levelFour 1 (weightIndex 5 2 0 (J i)-2) 6 := by
  exact Appendix.lemma_symbolshift levelFour 1 (s := 7) (J := J) (by decide) 2 (by decide)
    (by simpa using hJ.real_limit) (by simpa using hJ.padic_limit) (by decide)

example {J : ℕ → ℕ} (hJ : Approach 5 1 atTop J) :
    ∀ᶠ i in atTop, symbolHeight levelFour 1 (weightIndex 5 2 1 (J i)) 7 =
      twistHeight levelFour 1 1 7 + symbolHeight levelFour 1 (weightIndex 5 2 1 (J i)-2) 6 := by
  exact Appendix.quadratic_shift levelFour 1 (J := J) (by decide) 2
    (by simpa using hJ.real_limit) (by simpa using hJ.padic_limit) 6

end SymbolExamples

-- The quotient of a Jordan block by its first coordinate is
-- equivariant even when no invariant complement is available.
example (z : ℚ_[5]) : Transfer.Subquotient !![z] !![z,1; 0,z] := by
  refine ⟨2,!![z,1; 0,z],1,!![0,1],?_,by simp,?_,?_⟩
  · intro x y h
    simpa using h
  · intro y
    refine ⟨![0,y 0],?_⟩
    ext i
    fin_cases i
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

example : Manuscript.weight 5 1 1 312 = 1251 := by decide
example : Manuscript.weight 5 1 1 (-3) = -9 := by decide

#print axioms LocalMatrix.integral_representatives
#print axioms LocalMatrix.cosetChange_stabilizer
#print axioms LocalMatrix.point_sum
#print axioms LocalMatrix.values_untwisted
#print axioms LocalMatrix.values_quadratic
#print axioms LocalMatrix.coset_untwisted
#print axioms LocalMatrix.coset_quadratic
-- The two large finite witnesses are closed terms, with no hypotheses.
example : Nonempty (Five.System.Cert 1 1) := ⟨Five.System.fullCertificate⟩
example : Nonempty (Five.System.Cert 1 2) := ⟨Five.System.shortCertificate⟩

#print axioms AppendixA.Expansion.filteredEquiv
#print axioms AppendixA.Expansion.local_graded
#print axioms LocalMatrix.T_expansion
#print axioms Quadratic.short_bijective
#print axioms Quadratic.shortEquiv
#print axioms Truncation.local_determinant
#print axioms Packed.row_product
#print axioms Packed.checkProduct_sound
#print axioms PadicWitness.lift_inverse
#print axioms PadicWitness.lift_rows
#print axioms PadicWitness.simultaneous
#print axioms Five.System.signed_precision
#print axioms Five.System.Check.verifiedOne
#print axioms Five.System.Check.verifiedTwo
#print axioms Five.System.fullCertificate
#print axioms Five.System.shortCertificate
#print axioms Five.System.full_large
#print axioms Five.System.short_large
#print axioms Five.System.reassembly
#print axioms Five.System.certificate
#print axioms Five.System.five_large
#print axioms Five.System.five_large_signed
#print axioms Five.System.Reassembly.certificate
#print axioms Five.System.Reassembly.signed_large
#print axioms Five.System.crossing
#print axioms Five.Integral.Factors.factorization
#print axioms Five.Integral.height
#print axioms Five.System.height_of_window
#print axioms Five.System.signedWindow
#print axioms Five.System.values_exceptional
#print axioms Five.System.coset_exceptional
#print axioms Symbols.Setup.double_coset
#print axioms Symbols.Setup.hecke_eq
#print axioms Symbols.Frame.transition_polynomial
#print axioms Symbols.Setup.equation_values
#print axioms Symbols.localarea
#print axioms Symbols.quadratic_area
#print axioms Symbols.exceptional_area
#print axioms LocalMatrix.T_valuation
#print axioms LocalMatrix.T_smith
#print axioms LocalMatrix.Tchi_valuation
#print axioms LocalMatrix.Tchi_smith
#print axioms Twisted.Weights.tests
#print axioms LocalMatrix.full_quadratic
#print axioms LocalMatrix.operator_untwisted
#print axioms LocalMatrix.operator_quadratic
#print axioms Five.System.positive_mod
#print axioms Five.System.large
#print axioms Five.System.copies
#print axioms Five.terminal_full
#print axioms Five.finite_omitted
#print axioms Untwisted.canonical_valuation
#print axioms Pairing.divided_entry
#print axioms Pairing.legendre_form
#print axioms Twisted.monomial_iff
#print axioms LocalResults.untwisted_smith
#print axioms LocalResults.quadratic_smith
#print axioms LocalResults.untwisted_height
#print axioms LocalResults.quadratic_height
#print axioms Five.exceptional_area

#print axioms Symbols.lemma_local
#print axioms Symbols.symbol_shift
#print axioms Symbols.symbolsharp
#print axioms Symbols.quadratic_symbols
#print axioms Symbols.proposition_quadratic
#print axioms Symbols.classsharp

#print axioms Symbols.CuspTree.basis
#print axioms Symbols.LevelIndex.frame
#print axioms Symbols.symbol_logGauss
#print axioms Symbols.full_equivariance
#print axioms Symbols.Approach.iff_limits
#print axioms Appendix.localarea
#print axioms Appendix.quadratic_area
#print axioms Appendix.exceptional_area
#print axioms Appendix.lemma_local
#print axioms Symbols.unit_limit
#print axioms Appendix.lemma_symbolshift
#print axioms Appendix.quadratic_shift
#print axioms Appendix.twist_bound
#print axioms Appendix.weight_reduction
#print axioms Appendix.integral_symbols
#print axioms Appendix.quadratic_symbols
#print axioms Appendix.classsharp
#print axioms Appendix.proposition_quadratic

#print axioms Transfer.old_det
#print axioms Transfer.old_norm
#print axioms Transfer.new_norm
#print axioms Transfer.factors_of_dvd
#print axioms Transfer.Factors.compare
#print axioms Appendix.two_copies
#print axioms Appendix.sharp_of_classical_data
#print axioms Appendix.quadratic_of_classical_data
#print axioms Transfer.Subquotient.divides
#print axioms Transfer.TraceSystem.quotient_square
#print axioms Transfer.TraceSystem.twoCopies_series
#print axioms Appendix.classical_of_cusp_data
#print axioms Appendix.comparison_of_cusp_data
#print axioms Appendix.quadratic_of_cusp_data
#print axioms Appendix.sharp_of_cusp_data
#print axioms Manuscript.weight_formula
#print axioms Manuscript.lemma_local
#print axioms Manuscript.quadratic_symbols
#print axioms Manuscript.proposition_quadratic

/- The audit is independent of the list of example theorems. A newly
imported declaration in the library namespace is checked automatically. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  for file in ← System.FilePath.readDir "PaperLean" do
    if file.path.extension != some "lean" then continue
    let modName := Name.str `PaperLean (file.fileName.dropEnd 5).toString
    unless env.header.moduleNames.contains modName do
      throwError "The library does not import {modName}"
    modules := modules + 1
  if modules == 0 then throwError "No source modules found"
  logInfo m!"Imported all {modules} source modules"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut proofs : Nat := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants do
    unless (`PaperLean).isPrefixOf name && !name.isInternal do continue
    checked := checked + 1
    if info.isTheorem then proofs := proofs + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "Unexpected dependency {ax} in {name}"
      used := used.insert ax
  if proofs == 0 then throwError "No PaperLean theorems found"
  logInfo m!"Checked {checked} declarations, including {proofs} theorems"
  logInfo m!"Axioms used {used.toList}"
