module

public import PaperLean.SymbolInvariance

/-!
# Change of coefficients for partial modular symbols

Extension of scalars on values intertwines the double-coset
operators and sends each entry in frame coordinates to the
corresponding entry over the new ring. This also applies to a
reduction of the coefficient ring.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix Polynomial


variable {R S : Type*} [CommRing R] [CommRing S] {κ L p : ℕ}
variable (σ : R →+* S) (χ : ZMod L →* R)

def changeCharacter : ZMod L →* S := σ.toMonoidHom.comp χ

theorem change_slash (κ : ℕ) (A : IntMat2) :
    (slash χ κ A).map σ = slash (changeCharacter σ χ) κ A := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,slash,Matrix.smul_apply,smul_eq_mul,map_mul,symPower,
    of_apply,← coeff_map]
  simp [actionPolynomial,slash,symPower,changeCharacter]

def changePower (κ : ℕ) : Power R κ →ₗ[ℤ] Power S κ where
  toFun f i := σ (f i)
  map_add' f g := by funext i; exact map_add σ _ _
  map_smul' z f := by funext i; simp [zsmul_eq_mul]

theorem change_act (A : IntMat2) (v : Power R κ) :
    changePower σ κ (act χ A v) = act (changeCharacter σ χ) A (changePower σ κ v) := by
  rw [act_apply,act_apply,← change_slash]
  funext i
  simp [changePower,mulVec,dotProduct]

variable {χ}

def changeSymbol (f : Symbol χ p κ) : Symbol (changeCharacter σ χ) p κ :=
  ⟨(changePower σ κ).comp f.val,by
    intro D g
    rw [LinearMap.comp_apply,equivariant,change_act,LinearMap.comp_apply]⟩

@[simp] theorem change_apply (f : Symbol χ p κ) (D : Divisor) (i : Fin (κ+1)) :
    (changeSymbol σ f).val D i = σ (f.val D i) := rfl

variable [Fact p.Prime] (u : Setup L p)

theorem change_hecke (f : Symbol χ p κ) :
    changeSymbol σ (u.hecke χ κ f) = u.hecke (changeCharacter σ χ) κ (changeSymbol σ f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro D
  change changePower σ κ ((u.hecke χ κ f).val D) = _
  rw [Setup.hecke_apply,Setup.hecke_apply,map_sum]
  exact sum_congr rfl fun a _ => change_act σ χ (u.sigma a) _

variable {I Ω : Type} [Fintype Ω] [DecidableEq Ω] (b : Frame (L*p) I)
variable (e : Order Ω I κ) (χ)

omit [Fact p.Prime] [Fintype Ω] in
theorem change_single (j : Ω) :
    changeSymbol σ ((b.coordinates e χ).symm (Pi.single j 1)) =
      (b.coordinates e (changeCharacter σ χ)).symm (Pi.single j 1) := by
  apply (b.coordinates e (changeCharacter σ χ)).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  change σ ((b.coordinates e χ) ((b.coordinates e χ).symm (Pi.single j 1)) i) = _
  rw [LinearEquiv.apply_symm_apply]
  by_cases h : i=j <;> simp [h]

theorem change_matrix :
    (matrixIn b e (u.hecke χ κ)).map σ = matrixIn b e (u.hecke (changeCharacter σ χ) κ) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,matrixIn,matrixIn,LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
  change (changeSymbol σ (u.hecke χ κ ((b.coordinates e χ).symm (Pi.single j 1)))).val
    (b.base (e i).1) (e i).2 = _
  rw [change_hecke,change_single]
  rfl

theorem change_charpolyRev (A : Matrix Ω Ω R) :
    A.charpolyRev.map σ = (A.map σ).charpolyRev := by
  change (Polynomial.mapRingHom σ) _ = _
  rw [charpolyRev, RingHom.map_det, RingHom.mapMatrix_apply, charpolyRev]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [h, Matrix.smul_apply, coe_mapRingHom]

theorem change_determinant :
    (matrixIn b e (u.hecke χ κ)).charpolyRev.map σ =
      (matrixIn b e (u.hecke (changeCharacter σ χ) κ)).charpolyRev := by
  rw [change_charpolyRev,change_matrix]


end PaperLean.Symbols
