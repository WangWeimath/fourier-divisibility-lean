module

public import PaperLean.Layers
public import PaperLean.Gauss
public import PaperLean.TaylorRows
import Mathlib.Tactic.Ring

/-!
# The untwisted loss from the local expansion

The hypotheses are coordinate identifications, the unreduced sums after
division by p, and integral block data at the cutoff. Neither the kernel
of the connecting homomorphism, nor Smith exponents, nor nonvanishing
of the reduced determinant is assumed.
-/
@[expose] public section
noncomputable section
namespace PaperLean.AppendixA

open Polynomial Module Matrix Finset Graded Connecting Truncation

variable {p : ℕ} [hp : Fact p.Prime] {a t q r : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

local instance finitePoly (k : ℕ) : Module.Finite K (degreeLT K k) :=
  Module.Finite.equiv (degreeLTEquiv K k).symm

omit hp in
theorem lengths (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ q) :
    (∑ i : Fin q, ((p*q-t+1-1-i.val)/q+1)) = p*q-t+1 := by
  have hh (i : Fin q) : (p*q-t+1-1-i.val)/q+1 =
      p-1 + if i.val ≤ q-t then 1 else 0 := by
    rw [Nat.add_sub_cancel, layer_size hp5 ht htq i.isLt]
    split <;> omega
  let b : Fin q := ⟨q-t, by omega⟩
  have he : univ.filter (fun i : Fin q => i.val ≤ q-t) = Iic b := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iic]
    rfl
  simp_rw [hh]
  rw [sum_add_distrib, ← card_filter, he, Fin.card_Iic, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  have hmul : q*(p-1)+q = p*q := by
    rw [mul_comm q, ← Nat.succ_mul, show (p-1).succ = p by omega]
  dsimp [b]
  omega

theorem layers_dim (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ q) (r : ℕ) :
    finrank K (Fin r → Layers p q (p*q-t+1)) = 2*r*(p*q-t+1) := by
  have h (m : ℕ) : finrank K (degreeLT K m) = m := by
    rw [(degreeLTEquiv K m).finrank_eq]; simp
  unfold Layers
  rw [finrank_pi_fintype]
  simp only [finrank_pi_fintype, finrank_prod, h, sum_add_distrib, lengths hp5 ht htq,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

variable {I J H : Type*} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℤ_[p]} {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}

/-- Coordinate input from the paper. The output coordinates can record
twice the moments, hence they take values in pairs of polynomials.
The last equation involves all shifts, before the power sum elimination. -/
structure Expansion (hA : Presents A F) (r a t : ℕ) where
  input : F.ker ≃ₗ[K] (Fin r → Layers p (p^a) (p*p^a-t+1))
  output : ((I → K) ⧸ F.range) →ₗ[K] (Fin r → K[X] × K[X])
  formula : ∀ v i, output (boundary hA v) i = assemble (input v i)

omit [DecidableEq I] in
theorem expansion_injective (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    {hA : Presents A F} (data : Expansion hA r a t) :
    Function.Injective (boundary hA) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply data.input.injective
  rw [map_zero]
  funext i
  apply assemble_kernel hp5 ht htq
  rw [← data.formula, hv, map_zero]
  rfl

/-- Lemma local-divisors in the coordinates of the expansion. -/
theorem elementary_divisors (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    {hA : Presents A F} (data : Expansion hA r a t) :
    (∃ (S : Finset I) (P Q : Matrix I I R), S.card = 2*r*(p*p^a-t+1) ∧
      IsUnit P.det ∧ IsUnit Q.det ∧ A * P = Q * diagP p S) ∧
    A.det ≠ 0 ∧ A.det.valuation = 2*r*(p*p^a-t+1) ∧
    ∃ B : Matrix I I R, B.map (algebraMap R ℚ_[p]) =
      (p : ℚ_[p]) • (A.map (algebraMap R ℚ_[p]))⁻¹ := by
  have hi := expansion_injective hp5 ht htq data
  have he := data.input.finrank_eq.trans (layers_dim hp5 ht htq r)
  obtain ⟨hn,hv⟩ := det_valuation hA hi
  exact ⟨he ▸ diagonalize hA hi, hn, hv.trans he, integral_p_inv hA hi⟩

/-- Exact local Gauss loss 2 r n in the integral block coordinates of A.4. -/
theorem exact_loss [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) {hA : Presents A F}
    (data : Expansion hA r a t) (rows : Rows p I J H)
    (hB : IsUnit rows.B.det) (hE : IsUnit rows.E.det)
    (hz : (∃ V₀, rows.V = A * V₀) ∨ rows.Y.map ρ * rows.L.map ρ = 0) :
    GaussExact (original rows A).det (2*r*(p*p^a-t+1)) := by
  have hi := expansion_injective hp5 ht htq data
  have he := data.input.finrank_eq.trans (layers_dim hp5 ht htq r)
  rw [← he]
  exact (local_loss rows hA hi hB hE hz).2.2

end PaperLean.AppendixA

