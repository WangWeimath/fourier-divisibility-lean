module

public import PaperLean.Residues

/-!
# Untwisted shifts in the original variable

Write each input as a sum of polynomials of the form `X^i fᵢ(X^q)`. For
`q = p^a`, the finite and infinite shifts on the layers then assemble into
the shifts of Appendix A.3 in the original variable. The finite Taylor
remainders and the polynomial part at infinity are both taken after
recombining the layers.
-/

@[expose] public section
noncomputable section
namespace PaperLean.RawShifts

open Polynomial Finset Graded

variable {p q n : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- Finite shifts followed by Taylor truncation at the original cutoff. -/
def finite (q n : ℕ) (c : K) (f g : K[X]) : K[X] :=
  cut n c (∑ r ∈ Icc 1 (p-1), C (2 / (r : K)) * (X-C c)^(q*r) *
    ∑ b : K, C (((b-c)^(r+1))⁻¹) * (f + C b*g))

/-- Shifts at infinity, with negative powers removed by division by `X^(p*q)`. -/
def infinity (q : ℕ) (f g : K[X]) : K[X] :=
  (∑ r ∈ Icc 1 (p-1), C (-(2 : K) / (r : K)) * X^(q*(p-r)) *
    ∑ b : K, C (b^r) * (f + C b*g)) /ₘ X^(p*q)

private theorem embed_factor (q i : ℕ) (u : K) (m v : K[X]) :
    embedLayer p q i (C u * m * v) =
      C u * expand K q m * embedLayer p q i v := by
  simp only [embedLayer, LinearMap.coe_mk, AddHom.coe_mk, map_mul, expand_C]
  ac_rfl

private theorem embed_scalar (q i : ℕ) (u : K) (v : K[X]) :
    embedLayer p q i (C u * v) = C u * embedLayer p q i v := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

private theorem weighted_sum (u : K) (m : K[X]) (w : K → K) (f g : Fin q → K[X]) :
    (∑ i : Fin q, embedLayer p q i.val
      (C u * m * ∑ b : K, C (w b) * (f i + C b * g i))) =
    C u * expand K q m * ∑ b : K, C (w b) *
      ((∑ i : Fin q, embedLayer p q i.val (f i)) +
        C b * ∑ i : Fin q, embedLayer p q i.val (g i)) := by
  simp_rw [embed_factor, map_sum, embed_scalar, map_add, embed_scalar]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, sum_add_distrib, ← mul_sum]

/-- Add the finite terms at a fixed center before summing the moments. -/
theorem finite_sum (a n : ℕ) (c : K) (f g : Fin (p^a) → K[X]) :
    (∑ i : Fin (p^a), localTerm (p^a) n i.val c (f i) (g i)) =
    finite (p^a) n c (∑ i, embedLayer p (p^a) i.val (f i))
      (∑ i, embedLayer p (p^a) i.val (g i)) := by
  simp only [localTerm, finite, cut, ← modByMonicHom_apply, ← map_sum]
  simp_rw [map_sum (embedLayer p (p^a) _)]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [show (X-C c)^(p^a*r) = expand K (p^a) ((X-C c)^r) by
    rw [expand_center, Nat.mul_comm]]
  exact weighted_sum _ _ (fun b => ((b-c)^(r+1))⁻¹) f g

/-- At infinity the original power `p*q` governs the polynomial part. -/
theorem infinity_sum (f g : Fin q → K[X]) :
    (∑ i : Fin q, (embedLayer p q i.val
      (∑ r ∈ Icc 1 (p-1), infinityShift r (f i) (g i))) /ₘ X^(p*q)) =
    infinity q (∑ i, embedLayer p q i.val (f i)) (∑ i, embedLayer p q i.val (g i)) := by
  simp only [infinity, ← divByMonicHom_apply, ← map_sum]
  simp_rw [map_sum (embedLayer p q _)]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [show (X : K[X])^(q*(p-r)) = expand K q (X^(p-r)) by
    rw [map_pow, expand_X, pow_mul]]
  exact weighted_sum _ _ (fun b => b^r) f g

/-- The assembled graded calculation equals the unsimplified shifts in
the original variable. Both components give twice the corresponding moment. -/
theorem assemble_eq (a : ℕ) (hq : p^a ≤ n) (hp : 0 < p^a) (x y : Fin n → K) :
    let f := ((degreeLTEquiv K n).symm x).val
    let g := ((degreeLTEquiv K n).symm y).val
    Graded.assemble (fun i =>
      (Residues.split p (p^a) n hq hp x i, Residues.split p (p^a) n hq hp y i)) =
      (2*g + ∑ c, finite (p^a) n c f g,
       -(2*f) + (∑ c, C c * finite (p^a) n c f g) + infinity (p^a) f g) := by
  let u := fun i : Fin (p^a) => (Residues.split p (p^a) n hq hp x i).val
  let v := fun i : Fin (p^a) => (Residues.split p (p^a) n hq hp y i).val
  have hfinite (c : K) := finite_sum a n c u v
  have hinfinity := infinity_sum u v
  unfold u v at hfinite hinfinity
  simp only [Residues.split_reconstruct] at hfinite hinfinity
  dsimp only [Graded.assemble, layerOutput]
  apply Prod.ext
  · dsimp only
    rw [sum_add_distrib, ← mul_sum, Residues.split_reconstruct, sum_comm]
    simp_rw [hfinite]
  · dsimp only
    rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum,
      Residues.split_reconstruct, sum_comm, hinfinity]
    simp_rw [← mul_sum, hfinite]

end PaperLean.RawShifts
