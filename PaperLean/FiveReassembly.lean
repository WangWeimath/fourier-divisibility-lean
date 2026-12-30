module

public import PaperLean.FiveSystems
public import PaperLean.FiveComponents

/-!
# Reassembly of the two exceptional certificate problems

The components use the actual blocks at D = 250. Completion sends
omitted outputs from the last component to retained coordinates of the
other components. This support condition alone makes the correction
square-zero after composition with the block diagonal row witness.

The remaining comparisons concern the five concrete matrices of the
large problem. They do not refer to the witnesses of either certificate.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five

open Matrix
local notation "S" => ZMod 625

/-- A change of coordinates between two finite index types. -/
structure Coordinates (I I' : Type*) [Fintype I] [Fintype I']
    [DecidableEq I] [DecidableEq I'] where
  forward : Matrix I' I S
  backward : Matrix I I' S
  right_inv : forward * backward = 1
  left_inv : backward * forward = 1

/-- The input and retained output bases can be changed independently. -/
def Certificate.changeCoordinates {I I' J L T : Type*}
    [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
    {A : Matrix I I S} {C : Matrix I J S} {H : Matrix I T S}
    {R : Matrix L I S} {E : Matrix L J S}
    (c : Certificate A C H R E) (input : Coordinates I' I) (output : Coordinates I I') :
    Certificate (output.forward * A * input.forward) (output.forward * C)
      (output.forward * H) (R * input.forward) E where
  B := input.backward * c.B * output.backward
  Y := c.Y * output.backward
  inverse := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ input.forward,
      input.right_inv, Matrix.mul_one, Matrix.mul_assoc _ A, c.inverse, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, output.right_inv]
  rows := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc c.Y, output.left_inv,
      Matrix.mul_one, c.rows]
  extra := by
    rw [← Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc c.Y, output.left_inv,
      Matrix.mul_one, c.extra]
  terminal := by
    rw [← Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc c.Y, output.left_inv,
      Matrix.mul_one, c.terminal]

namespace System

local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {Q t : ℕ}

/-- Only the last component of the second system has length 249. -/
def componentType (t : ℕ) (i : Fin Q) : ℕ :=
  if t = 2 ∧ i.val + 1 = Q then 2 else 1

/-- Agreement with the lengths obtained by splitting polynomial coefficients. -/
theorem component_length (t : ℕ) (i : Fin Q) :
    length 1 (componentType t i) = componentLength t i := by
  unfold componentType componentLength
  split <;> rfl

abbrev ComponentLow (Q t : ℕ) := Σ i : Fin Q, Low (length 1 (componentType t i))
abbrev ComponentPoint (Q : ℕ) := Σ _ : Fin Q, Point
abbrev ComponentLast (Q : ℕ) := Σ _ : Fin Q, Last
abbrev ComponentOmitted (Q : ℕ) := Σ _ : Fin Q, Omitted

def componentA (Q t : ℕ) : Matrix (ComponentLow Q t) (ComponentLow Q t) S :=
  blockDiagonal' fun i : Fin Q => (blocks 1 (componentType t i)).A.map φ

def componentC (Q t : ℕ) : Matrix (ComponentLow Q t) (ComponentPoint Q) S :=
  blockDiagonal' fun i : Fin Q => (blocks 1 (componentType t i)).C.map φ

def componentH (Q t : ℕ) : Matrix (ComponentLow Q t) (ComponentLast Q) S :=
  blockDiagonal' fun i : Fin Q => (H (length 1 (componentType t i))).map φ

def componentR (Q t : ℕ) : Matrix (ComponentOmitted Q) (ComponentLow Q t) S :=
  blockDiagonal' fun i : Fin Q => (blocks 1 (componentType t i)).R.map φ

def componentE (Q t : ℕ) : Matrix (ComponentOmitted Q) (ComponentPoint Q) S :=
  blockDiagonal' fun i : Fin Q => (blocks 1 (componentType t i)).E.map φ

/-- Choose the appropriate one of the two base certificates. -/
def base (full : Cert 1 1) (short : Cert 1 2) (t : ℕ) (i : Fin Q) :
    Cert 1 (componentType t i) := by
  unfold componentType
  split
  · exact short
  · exact full

/-- Form the direct sum of the concrete finite problems. -/
def sumCertificate (Q t : ℕ) (full : Cert 1 1) (short : Cert 1 2) :
    Certificate (componentA Q t) (componentC Q t) (componentH Q t)
      (componentR Q t) (componentE Q t) :=
  directSum (fun i : Fin Q => base full short t i)

/-- Nonzero completion entries read the last component and write to a
different component. The zero completion also satisfies this condition. -/
def CompletionSupport (U : Matrix (ComponentLow Q t) (ComponentOmitted Q) S) : Prop :=
  ∀ i l, U i l ≠ 0 → i.1.val + 1 ≠ Q ∧ l.1.val + 1 = Q

theorem CompletionSupport.square_zero
    {U : Matrix (ComponentLow Q t) (ComponentOmitted Q) S} (hu : CompletionSupport U)
    (Y : ∀ i : Fin Q, Matrix Omitted (Low (length 1 (componentType t i))) S) :
    U * blockDiagonal' Y * U = 0 := by
  ext i l
  rw [Matrix.zero_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : U j l = 0
  · rw [hj, mul_zero]
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : U i k = 0
  · rw [hk, zero_mul, zero_mul]
  have hne : k.1 ≠ j.1 := by
    intro he
    apply (hu j l hj).1
    rw [← he]
    exact (hu i k hk).2
  rw [blockDiagonal'_apply, dite_eq_right hne, mul_zero, zero_mul]

/-- Matrix identities for the exceptional system in degree-major coordinates.

The input map separates components, and the output map reassembles the
retained rows. The matrices P, D and N distribute the extra column, read
the five omitted rows and restrict the terminal columns, respectively.
Completion U acts on the component system before these operations.
-/
structure Reassembly (Q t : ℕ) where
  input : Coordinates (Low (length Q t)) (ComponentLow Q t)
  output : Coordinates (ComponentLow Q t) (Low (length Q t))
  U : Matrix (ComponentLow Q t) (ComponentOmitted Q) S
  P : Matrix (ComponentPoint Q) Point S
  D : Matrix Omitted (ComponentOmitted Q) S
  N : Matrix (ComponentLast Q) Last S
  support : CompletionSupport U
  low : (blocks Q t).A.map φ =
    output.forward * (componentA Q t - U * componentR Q t) * input.forward
  extra : (blocks Q t).C.map φ =
    output.forward * ((componentC Q t - U * componentE Q t) * P)
  omitted : (blocks Q t).R.map φ = (D * componentR Q t) * input.forward
  corner : (blocks Q t).E.map φ = D * componentE Q t * P
  terminal : (H (length Q t)).map φ = output.forward * (componentH Q t * N)

/-- A completed component certificate uses no assumptions about the
entries of the two finite row witnesses. -/
def completedCertificate (full : Cert 1 1) (short : Cert 1 2)
    {U : Matrix (ComponentLow Q t) (ComponentOmitted Q) S} (hu : CompletionSupport U) :
    Certificate (componentA Q t - U * componentR Q t)
      (componentC Q t - U * componentE Q t) (componentH Q t)
      (componentR Q t) (componentE Q t) :=
  complete (sumCertificate Q t full short) U
    (hu.square_zero (fun i => (base full short t i).Y))

/-- Transport the two finite certificates to the original large matrix. -/
def Reassembly.certificate (r : Reassembly Q t) (full : Cert 1 1) (short : Cert 1 2) :
    Cert Q t := by
  change Certificate ((blocks Q t).A.map φ) ((blocks Q t).C.map φ)
    ((H (length Q t)).map φ) ((blocks Q t).R.map φ) ((blocks Q t).E.map φ)
  rw [r.low, r.extra, r.terminal, r.omitted, r.corner]
  exact (recombine (completedCertificate full short r.support) r.P r.D r.N).changeCoordinates
    r.input r.output

theorem Reassembly.large (r : Reassembly Q t) (full : Cert 1 1) (short : Cert 1 2) :
    Large (blocks Q t) :=
  System.large (r.certificate full short)

theorem Reassembly.large_of_agreement (r : Reassembly Q t)
    (full : Cert 1 1) (short : Cert 1 2) {V : Blocks (length Q t)} (hv : Agreement Q t V) :
    Large V :=
  hv.large (r.certificate full short)

end System
end PaperLean.Five
