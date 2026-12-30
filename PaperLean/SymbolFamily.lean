module

public import PaperLean.SymbolHeights
public import PaperLean.WeightShift

/-!
# A fixed family for every integral weight

Expand the pushed generators in the first orbit basis. For each
coset the support, coefficients and matrices are independent of the
weight. The resulting family gives the actual Hecke matrix and
satisfies the hypotheses of the finite-precision derivative argument.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix Polynomial Radius Truncation

variable {p L s r n κ : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "O" => ℤ_[p]

variable {h m : ℕ}
local notation "π" => (PadicInt.toZModPow (p := p) m)

namespace Setup

variable (u : Setup L p)

private theorem upper_right : ((u.rep (some 0)).mat 0 1 : K) = -1 := by
  have he := (u.rep (some 0)).det
  rw [det_fin_two] at he
  have h := congrArg (Int.castRingHom K) he
  simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_mul,Int.cast_one,u.finite_top,
    zero_mul,u.finite_lower,mul_one,zero_sub] at h
  exact neg_eq_iff_eq_neg.mp h

theorem sigma_bottom (a : K) : (u.sigma a 1 1 : K) = 1 := by
  rw [sigma,W,← Matrix.mul_assoc,Level.inv_mat,adjugate_fin_two]
  simp [diagonalP, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, finite_lower, finite_bottom, upper_right]

theorem good (a : K) (g : Level (L*p)) :
    Admissible ((g.mat * u.sigma a).map (Int.castRingHom O)) := by
  have he : ∀ i, (p : O) ∣ (((g.mat * u.sigma a) i 0 : ℤ) : O) := by
    intro i
    rw [sigma,W,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_apply,Fin.sum_univ_two]
    simp [diagonalP]
  constructor
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,det_mul,g.det,u.sigma_det,one_mul]
    simp
  · exact he 0
  · exact he 1
  · rw [Connecting.unit_iff,Matrix.map_apply]
    simp only [Int.coe_castRingHom, Matrix.mul_apply,Fin.sum_univ_two,
      Int.cast_add,Int.cast_mul]
    simpa [lower_zero g, sigma_bottom] using bottom_ne g

variable {I : Type} [DecidableEq I]
variable (b : Frame (L*p) I) (χ : ZMod L →* ℤ_[p])

def weights (i : I) (a : K) : I × Level (L*p) →₀ ℤ :=
  b.orbit.repr (push (u.preservesSigma a) (b.base i))

def summand (i j : I) (a : K) (l : I × Level (L*p)) : Entries p :=
  let g := l.2.mat * u.sigma a
  fun k n t =>
    ((u.weights b i a l : O) * (if l.1=j then χ (g 1 1 : ZMod L) else 0)) *
      (actionPolynomial (g.map (Int.castRingHom O)) k t).coeff n

/-- Lemma symbol-matrix, with fixed integer orbit coefficients. -/
def family : Family p I where
  entry i j := ∑ a : K, ∑ l ∈ (u.weights b i a).support, u.summand b χ i j a l
  fixed _i _j := Fixed.sum _ fun a _ => Fixed.sum _ fun l _ =>
    Fixed.atom _ (u.good a l.2)

variable [Fintype I]

theorem family_matrix (κ : ℕ) :
    matrixIn b (Equiv.refl (I × Fin (κ+1))) (u.hecke χ κ) =
      (u.family b χ).window κ (κ+1) := by
  let e := Equiv.refl (I × Fin (κ+1))
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,t⟩
  let f := (b.coordinates e χ).symm (Pi.single (j,t) 1)
  rw [matrixIn,LinearMap.toMatrix'_apply]
  change (u.hecke χ κ f).val (b.base i) k = (u.family b χ).entry i j κ k.val t.val
  rw [hecke_apply,Finset.sum_apply,family]
  simp only [Finset.sum_apply]
  apply sum_congr rfl
  intro a _
  rw [b.expansion, map_sum, Finset.sum_apply]
  apply sum_congr rfl
  intro l _
  rw [map_zsmul,Pi.smul_apply,zsmul_eq_mul,← act_mul χ l.2.mat _ l.2.forget.lower]
  dsimp only [f]
  rw [Frame.single_value, act_apply]
  change (u.weights b i a l : O) * (slash χ κ (l.2.mat*u.sigma a) *ᵥ
    (if l.1=j then Pi.single t 1 else 0)) k = _
  by_cases hl : l.1=j
  · rw [ite_eq_left hl, mulVec_single_one]
    simp only [summand,hl,ite_true,Matrix.col,transpose_apply,slash,Matrix.smul_apply,smul_eq_mul,
      symPower,of_apply,mul_assoc]
  · simp [hl,summand]

theorem family_height (κ s : ℕ) (x : ℤ) :
    OperatorHeight (u.hecke χ κ) s x ↔ Height ((u.family b χ).window κ (κ+1)) s x := by
  rw [← family_matrix]
  exact height_iff _ (b.coordinates (Equiv.refl _) χ) _ _

end Setup

end PaperLean.Symbols
