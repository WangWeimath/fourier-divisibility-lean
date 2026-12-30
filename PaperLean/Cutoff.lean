module

public import PaperLean.AppendixA

/-!
# Vanishing and integrality at the cutoff

The first two criteria apply equally to the untwisted and quadratic
systems. For the second alternative of lemma local-determinant the
filtration is tested before inverting the connecting homomorphism.
-/
@[expose] public section
noncomputable section
namespace PaperLean.Connecting

open Matrix
variable {p : ℕ} [Fact p.Prime] {I J : Type*} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℤ_[p]} {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}
local notation "R" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

omit [Fintype I] [DecidableEq I] in
private theorem cancel_p {M N : Matrix J I R} (h : (p : R) • M = (p : R) • N) : M = N :=
  Matrix.ext fun i j => mul_left_cancel₀ (show (p : R) ≠ 0 from NeZero.ne _)
    (congrArg (fun T : Matrix J I R => T i j) h)

omit [Fintype I] [DecidableEq I] in
private theorem factor_p {M : Matrix J I R} (hM : M.map ρ = 0) :
    ∃ Y : Matrix J I R, M = (p : R) • Y := by
  have he (i : J) (j : I) : (p : R) ∣ M i j :=
    (zero_iff_dvd _).mp (congrArg (fun N : Matrix J I K => N i j) hM)
  choose Y hY using he
  exact ⟨Matrix.of Y, Matrix.ext hY⟩

/-- For a simple elementary-divisor system, the rows W A⁻¹ are
integral exactly when W annihilates the reduced kernel. -/
theorem row_integral_iff (hA : Presents A F) (hi : Function.Injective (boundary hA))
    (W : Matrix J I R) :
    (∃ Y, W = Y * A) ↔ ∀ x ∈ F.ker, W.map ρ *ᵥ x = 0 := by
  have hb := (bijective_iff_simple hA).mpr ((injective_iff_simple hA).mp hi)
  obtain ⟨S,hS,hs⟩ := scaled_inverse hA hi
  constructor
  · rintro ⟨Y,rfl⟩ x hx
    obtain ⟨y,rfl⟩ := red_surjective x
    rw [LinearMap.mem_ker, ← hA, red_mulVec] at hx
    rw [Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_zero]
  · intro hw
    have hzero : (W*S).map ρ = 0 := by
      apply Matrix.mulVec_injective
      funext y
      rw [Matrix.map_mul, ← mulVec_mulVec, zero_mulVec]
      apply hw
      rw [← inverse_range hA hb hS]
      exact ⟨y,rfl⟩
    obtain ⟨Y,hY⟩ := factor_p hzero
    refine ⟨Y, ?_⟩
    apply cancel_p
    rw [← Matrix.smul_mul, ← hY, Matrix.mul_assoc, hs, Matrix.mul_smul, Matrix.mul_one]

/-- The symmetry can be checked modulo p. This handles either sign. -/
theorem transpose_cutoff (hA : Presents A F) (hi : Function.Injective (boundary hA))
    (W : Matrix J I R) (V : Matrix I J R) (ε δ : K)
    (ha : (A.map ρ)ᵀ = ε • A.map ρ) (hv : V.map ρ = δ • (W.map ρ)ᵀ)
    (hw : ∀ x ∈ F.ker, W.map ρ *ᵥ x = 0) : ∃ V₀, V = A * V₀ := by
  obtain ⟨Y,hY⟩ := (row_integral_iff hA hi W).mpr hw
  obtain ⟨S,hs,hS⟩ := scaled_inverse hA hi
  have hz : (S*V).map ρ = 0 := by
    rw [Matrix.map_mul, hv, hY, Matrix.map_mul, transpose_mul, ha, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.map_mul, hS]
    have he : ((p : R) • (1 : Matrix I I R)).map ρ = 0 := by
      apply Matrix.ext
      intro i j
      simp
    rw [he, Matrix.zero_mul, smul_zero, smul_zero]
  obtain ⟨V₀,hV⟩ := factor_p hz
  refine ⟨V₀, ?_⟩
  apply cancel_p
  rw [← Matrix.mul_smul, ← hV, ← Matrix.mul_assoc, hs, Matrix.smul_mul, Matrix.one_mul]

end PaperLean.Connecting

namespace PaperLean.AppendixA
open Matrix Connecting Graded Truncation

variable {p : ℕ} [Fact p.Prime] {I J H : Type*} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℤ_[p]} {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}
  {r a t : ℕ} {hA : Presents A F}
local notation "R" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Second alternative: Y A = pW. The output coordinates of L are
bounded in residue and W kills inputs with that bound. No support
hypothesis on Y or the inverse of the boundary map is needed. -/
theorem residue_cutoff (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (data : Expansion hA r a t) (s : ℕ)
    (L : Matrix I I R) (Y W : Matrix J I R) (hY : Y*A = (p : R) • W)
    (hL : ∀ (x : I → K) (i : Fin r),
      let w := data.output (F.range.mkQ (L.map ρ *ᵥ x)) i
      Below (p^a) s w.1 ∧ Below (p^a) s w.2)
    (hW : ∀ v : F.ker, (∀ i (j : Fin (p^a)), s ≤ j.val → data.input v i j = 0) →
      W.map ρ *ᵥ v.val = 0) : Y.map ρ * L.map ρ = 0 := by
  have hi := expansion_injective hp5 ht htq data
  obtain ⟨S,hS,_⟩ := scaled_inverse hA hi
  have hYS : Y = W * S := by
    apply Connecting.cancel_p
    rw [← Matrix.smul_mul, ← hY, Matrix.mul_assoc, hS, Matrix.mul_smul, Matrix.mul_one]
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨z,rfl⟩ := red_surjective x
  have he : A *ᵥ S *ᵥ L *ᵥ z = (p : R) • (L *ᵥ z) := by
    rw [mulVec_mulVec (L *ᵥ z), hS, smul_mulVec, one_mulVec]
  have hk : red (S *ᵥ L *ᵥ z) ∈ F.ker := by rw [LinearMap.mem_ker, ← hA, he, red_p]
  let v : F.ker := ⟨red (S *ᵥ L *ᵥ z),hk⟩
  have hv := boundary_eq hA (v := v) (x := S *ᵥ L *ᵥ z) rfl he
  rw [red_mulVec] at hv
  rw [hYS, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec,
    ← red_mulVec L, ← red_mulVec S]
  apply hW v
  intro i
  have hlow := hL (red z) i
  dsimp only at hlow
  rw [← hv, data.formula] at hlow
  have hn : p^a ≤ p*p^a-t+1 := by
    have ha : 2*p^a ≤ p*p^a := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsize (j : Fin (p^a)) : (p*p^a-t+1-1-j.val)/(p^a)+1 = p ∨
      (p*p^a-t+1-1-j.val)/(p^a)+1 = p-1 := by
    rw [Nat.add_sub_cancel, layer_size hp5 ht htq j.isLt]
    split <;> simp
  exact inverse_below hp5 hn hsize (data.input v i) s hlow.1 hlow.2

end PaperLean.AppendixA
