module

public import PaperLean.TwistedBoundary

/-!
# Quadratic moments before the residue decomposition

The input to the comparison consists of d+1 polynomials in X on each
copy. The finite remainder has modulus (X-c)^n and the polynomial part
at infinity is taken by dividing by X^(p*q). Both operations precede
the splitting into residue classes.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Twisted

open Polynomial Finset Graded Connecting Coordinates Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n d r a q : ℕ}
local notation "K" => ZMod p

/-- The multiplier before extraction of the polynomial part at infinity. -/
def infinitySymbol (p d j : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ s ∈ Icc 1 (p-1),
    C (((-1 : ZMod p)^d * ∑ b : ZMod p, b^s * b^j) / (s : ZMod p)) * X^(p-s)

/-- Contribution of the j-th input polynomial to moment k. -/
def polynomialColumn (q n d j k : ℕ) (f : K[X]) : K[X] :=
  C (Pairing.digit (Pairing.entry p d k j)) * f +
    ((∑ c : K, C (c^k) * cut n c (expand K q (TwistedShifts.finite d j c) * f)) +
      if k = d then (expand K q (infinitySymbol p d j) * f) /ₘ X^(p*q) else 0)

private theorem factor (q i : ℕ) (m f : K[X]) :
    embedLayer p q i (m*f) = expand K q m * embedLayer p q i f := by
  change X^i * expand K q (m*f) = expand K q m * (X^i * expand K q f)
  rw [map_mul, mul_left_comm]

theorem column_eq (i : Fin q) (n d j k : ℕ) (f : K[X]) :
    raw q n i.val d j k f = polynomialColumn q n d j k (embedLayer p q i.val f) := by
  have he : TwistedShifts.infinity d j f = high p (infinitySymbol p d j * f) := by
    rw [TwistedShifts.infinity, infinitySymbol, sum_mul]
  have hi (w : K[X]) :
      embedLayer p q i.val (high p w) = (embedLayer p q i.val w) /ₘ X^(p*q) :=
    (infinity_expand i.isLt p w).symm
  simp only [raw, polynomialColumn, he, hi, factor, expand_C]

theorem column_sum (q n d j k : ℕ) (f : Fin q → K[X]) :
    (∑ i : Fin q, raw q n i.val d j k (f i)) =
      polynomialColumn q n d j k (∑ i, embedLayer p q i.val (f i)) := by
  simp_rw [column_eq]
  unfold polynomialColumn
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  congr 1
  congr 1
  · rw [sum_comm]
    simp only [cut, ← modByMonicHom_apply, ← mul_sum, ← map_sum]
  · split
    · simp only [← divByMonicHom_apply, ← map_sum, ← mul_sum]
    · simp only [sum_const_zero]

/-- Reconstruct the unsplit polynomial in every input column. -/
theorem combined_eq (hn : q ≤ n) (hq : 0 < q)
    (u : Fin (d+1) → Fin n → K) (k : Fin (d+1)) :
    combined (fun i j => Residues.split p q n hn hq (u j) i) k =
      ∑ j : Fin (d+1), polynomialColumn q n d j.val k.val (poly (u j)) := by
  rw [combined, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [column_sum q n d j.val k.val (fun i => (Residues.split p q n hn hq (u j) i).val),
    Residues.split_reconstruct]
  rfl

variable {I : Type*} [Fintype I] {A : Matrix I I ℤ_[p]}
  {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}

/-- An equality of full polynomials in the original variable. No residue
filtration or choice of a highest nonzero layer occurs in this condition. -/
def PolynomialMoments (A : Matrix I I ℤ_[p]) (c : Chart F d r n)
    (hd₀ : 0 < d) (hd : d < p-1) (a : ℕ) : Prop :=
  ∀ v : F.ker, ∃ x y : I → ℤ_[p],
    red x = v.val ∧ A *ᵥ x = (p : ℤ_[p]) • y ∧
      ∀ b (k : Fin (d+1)), poly (fun i : Fin n => c.readMoments (red y) (b,i) k) =
        ∑ j : Fin (d+1), polynomialColumn (p^a) n d j.val k.val
          (poly (fun i : Fin n => c.kernel hd₀ hd v (b,i) j))

theorem PolynomialMoments.comparison {c : Chart F d r n} {hd₀ : 0 < d} {hd : d < p-1}
    (h : PolynomialMoments A c hd₀ hd a) (hn : p^a ≤ n) :
    MomentComparison A c hd₀ hd hn := by
  intro v
  obtain ⟨x,y,hx,hy,hm⟩ := h v
  refine ⟨x,y,hx,hy,fun b k => ?_⟩
  rw [hm b k]
  exact (combined_eq hn (pow_pos hp.out.pos a)
    (fun j i => c.kernel hd₀ hd v (b,i) j) k).symm

end PaperLean.Twisted
