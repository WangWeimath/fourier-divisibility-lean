module

public import PaperLean.Graded
public import PaperLean.Bases

/-!
# Cancellation of the first shift on the point kernel

The degree bound in the cutoff argument of Appendices A.4 and B.2 applies
to every coefficient separately. The resulting polynomial identities
hold before Taylor truncation, including after reversal at infinity.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Graded

open Local Coordinates Finset Polynomial
variable {p d n : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- Both scalar sums vanish on every vector in the point kernel. -/
theorem cutoff_kernel (hd : 0 < d) (h : d+1 < p-1)
    (x : Points p) (hx : x ∈ LinearMap.ker (point p d)) (c : K) :
    (∑ b : K, x.1 b / (b-c)^(d+1)) = 0 ∧ (∑ b : K, b * x.1 b) = 0 := by
  rw [ker_point hd (by omega), LinearMap.mem_range] at hx
  obtain ⟨f,rfl⟩ := hx
  exact cutoff h f.val (deg_bound f) c

private theorem weighted_poly_zero (w : K → K) (x : Fin n → Points p)
    (h : ∀ i, ∑ b : K, w b * (x i).1 b = 0) :
    ∑ b : K, C (w b) * poly (fun i => (x i).1 b) = 0 := by
  simp_rw [poly_sum, mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by rw [← sum_mul, ← map_sum, h, map_zero, zero_mul]

/-- Assemble coefficient vectors in the point kernel into polynomials.
The finite and infinite first-shift coefficients vanish in K[X]. -/
theorem cutoff_polynomials (hd : 0 < d) (h : d+1 < p-1)
    (x : Fin n → Points p) (hx : ∀ i, x i ∈ LinearMap.ker (point p d)) (c : K) :
    (∑ b : K, C ((b-c)⁻¹^(d+1)) * poly (fun i => (x i).1 b)) = 0 ∧
    (∑ b : K, C b * poly (fun i => (x i).1 b)) = 0 := by
  constructor
  · apply weighted_poly_zero (fun b => (b-c)⁻¹^(d+1)) x
    intro i
    simpa only [inv_pow, div_eq_mul_inv, mul_comm] using (cutoff_kernel hd h _ (hx i) c).1
  · exact weighted_poly_zero id x fun i => (cutoff_kernel hd h _ (hx i) c).2

/-- The form used in the cutoff argument, omitting the diagonal b = c
and reversing the coefficient positions at infinity. -/
theorem cutoff_first_shift (hd : 0 < d) (h : d+1 < p-1)
    (x : Fin n → Points p) (hx : ∀ i, x i ∈ LinearMap.ker (point p d)) (c : K) :
    (∑ b ∈ univ.erase c, C ((b-c)⁻¹^(d+1)) * poly (fun i => (x i).1 b)) = 0 ∧
    (∑ b : K, C b * poly (fun i : Fin n => (x i.rev).1 b)) = 0 := by
  constructor
  · have hf := (cutoff_polynomials hd h x hx c).1
    rw [← sum_erase_add _ _ (mem_univ c)] at hf
    simpa using hf
  · exact (cutoff_polynomials hd h (fun i : Fin n => x i.rev) (fun i => hx i.rev) c).2

end PaperLean.Graded
