module

public import PaperLean.PadicWitness
public import PaperLean.FiveLarge

/-!
# Retaining two digits of a five-adic certificate

The shared lifting theorem applies to the actual exceptional
blocks. In addition to integrality, the scaled inverse and the
omitted rows agree modulo 25 with the supplied finite matrices.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open LocalMatrix Matrix PadicWitness

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "O" => ℤ_[5]
local notation "S" => ZMod 625
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)
local notation "π" => (PadicInt.toZModPow (p := 5) 2 : ℤ_[5] →+* ZMod 25)

variable {q a t κ : ℕ} {g ginv : Point → Mat2 5}

def Retains (c : Cert q t) (V : Blocks (length q t)) : Prop :=
  ∃ (D : Matrix (Low (length q t)) (Low (length q t)) O)
    (Y : Matrix Omitted (Low (length q t)) O),
    Scaled V.A 2 D ∧ Y*V.A = V.R ∧
    D.map π = c.B.map (PadicWitness.reduce 5 2 2) ∧
    Y.map π = c.Y.map (PadicWitness.reduce 5 2 2)

theorem retained_digits (c : Cert q t) {V : Blocks (length q t)}
    (hv : Agreement q t V) : Retains c V := by
  have hb : V.A.map φ * c.B = ((5 : ℕ) : S)^2 • (1 : Matrix (Low (length q t)) (Low (length q t)) S) := by
    rw [hv.low,c.inverse]
    norm_num
  have hy : c.Y * V.A.map φ = V.R.map φ := by rw [hv.low,c.rows,hv.omitted]
  have hr : V.R.map φ * c.B = ((5 : ℕ) : S)^2 • c.Y := by
    rw [← hy,Matrix.mul_assoc,hb,Matrix.mul_smul,Matrix.mul_one]
  exact simultaneous (p := 5) (e := 2) (m := 2) (A := V.A) (B := c.B)
    (R := V.R) (Y₀ := c.Y) (by decide) hb hr

theorem signed_precision (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    (hg : RepresentativesAt 4 lift g ginv)
    (hw : 5^(a+7) ∣ κ+t) (hk : (κ+t)%4 = 2) (hn : length (5^a) t ≤ κ) :
    Retains (certificate ht ha) (signedBlocks (length (5^a) t) κ g ginv) :=
  retained_digits (certificate ht ha) (signed_agreement hg hw hk (by omega) hn)

end PaperLean.Five.System
