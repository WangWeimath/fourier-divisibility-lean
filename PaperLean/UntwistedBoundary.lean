module

public import PaperLean.IntegralRows
public import PaperLean.FiniteRow
public import PaperLean.InfinityRow

/-!
# The untwisted Taylor congruence implies the boundary formula

The comparison is entrywise modulo p², on the rows in the original
variable X. The kernel is never an input. We recover it by reduction,
choose affine integral lifts in H coordinates and read the two moments
of the quotient in G coordinates.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Untwisted

open Polynomial Matrix Coordinates Connecting Local
variable {p : ℕ} [Fact p.Prime] {r n a t : ℕ}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "π₀" => (C (p : R))

abbrev Ix (p r n : ℕ) := Index (ZMod p) r n
abbrev Input (p r n : ℕ) [Fact p.Prime] := Ix p r n → ℤ_[p]
abbrev Square (p r n : ℕ) [Fact p.Prime] := Matrix (Ix p r n) (Ix p r n) ℤ_[p]

def H (x : Input p r n) (b : Fin r) (c : K) :=
  poly (fun i => (source Reciprocal.lift r n x (b,i)).1 c)

def top (x : Input p r n) (b : Fin r) :=
  poly (fun i => (source Reciprocal.lift r n x (b,i)).2)

def G (y : Input p r n) (b : Fin r) :=
  fun i => target Reciprocal.lift r n y (b,i)

/-- The two rows of equation tay, with explicit precision and finite
binomial series. The row normalization by 2 is harmless for p ≥ 5. -/
structure TaylorLaw (A : Square p r n) (a : ℕ) : Prop where
  finite : ∀ x b c, π₀^2 ∣ row (G (A *ᵥ x) b) c - integralFinite a n c (H x b) (top x b)
  infinity : ∀ x b, π₀^2 ∣ lastRow (G (A *ᵥ x) b) - integralInfinity a (H x b)

theorem source_red (x : Input p r n) (i : Fin r × Fin n) :
    source id r n (red x) i =
      (ρ ∘ (source Reciprocal.lift r n x i).1, ρ (source Reciprocal.lift r n x i).2) := by
  have he : ρ ∘ Reciprocal.lift = (id : K → K) := funext Reciprocal.lift_red
  exact he ▸ source_map ρ Reciprocal.lift x i

theorem target_red (x : Input p r n) (i : Fin r × Fin n) :
    target id r n (red x) i =
      (ρ ∘ (target Reciprocal.lift r n x i).1, ρ (target Reciprocal.lift r n x i).2) := by
  have he : ρ ∘ Reciprocal.lift = (id : K → K) := funext Reciprocal.lift_red
  exact he ▸ target_map ρ Reciprocal.lift x i

private theorem read_coeff {x y : R[X]} (h : π₀^2 ∣ x-y) (i : ℕ) :
    ρ (x.coeff i) = (y.map ρ).coeff i := by
  obtain ⟨z,hz⟩ := h
  rw [sub_eq_iff_eq_add.mp hz, pow_two, mul_assoc, coeff_add, coeff_C_mul, map_add,
    map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add, coeff_map]

variable {A : Square p r n}

private theorem finite_point (hp5 : 5 ≤ p) (h : TaylorLaw A a) (x : Input p r n)
    (b : Fin r) (i : Fin n) (c : K) :
    (target id r n (red (A *ᵥ x)) (b,i)).1 c =
      (point p 1 (source id r n (red x) (b,i))).1 c := by
  have he := read_coeff (h.finite x b c) i.val
  rw [row, two_mul, coeff_add, poly_coeff, map_add,
    reduce_finite a n c (H x b) (top x b) (fun _ => poly_degree _) (poly_degree _),
    two_mul, coeff_add, ← two_mul, ← two_mul] at he
  have hn : (2 : K) ≠ 0 := by
    simpa using Quadratic.nonzero (p := p) (i := 2) (by decide) (by omega)
  have hh := mul_left_cancel₀ hn he
  rw [target_red, source_red]
  change ρ ((G (A *ᵥ x) b i).1 c) = _
  rw [hh, coeff_add, finsetSum_coeff]
  simp only [H, top, coeff_C_mul, coeff_map, poly_coeff, point, LinearMap.coe_mk,
    AddHom.coe_mk, Function.comp_apply, pow_one, div_eq_mul_inv]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem infinity_point (hp5 : 5 ≤ p) (h : TaylorLaw A a) (x : Input p r n)
    (b : Fin r) (i : Fin n) :
    (target id r n (red (A *ᵥ x)) (b,i)).2 =
      (point p 1 (source id r n (red x) (b,i))).2 := by
  have he := read_coeff (h.infinity x b) i.val
  rw [lastRow, two_mul, coeff_add, poly_coeff, map_add, reduce_infinity,
    coeff_neg, two_mul, coeff_add, ← two_mul, ← two_mul, ← mul_neg] at he
  have hn : (2 : K) ≠ 0 := by
    simpa using Quadratic.nonzero (p := p) (i := 2) (by decide) (by omega)
  have hh := mul_left_cancel₀ hn he
  rw [target_red, source_red]
  change ρ ((G (A *ᵥ x) b i).2) = _
  rw [hh, finsetSum_coeff]
  simp only [H, coeff_map, poly_coeff, point, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, pow_one, neg_one_mul]

/-- The two original substitutions give the point-matrix chart. -/
def TaylorLaw.chart (h : TaylorLaw A a) (hp5 : 5 ≤ p) :
    Chart (A.map ρ).mulVecLin 1 r n where
  source := source id r n
  target := target id r n
  action x i := by
    obtain ⟨y,rfl⟩ := red_surjective x
    rw [← presents_map A y]
    exact Prod.ext (funext (finite_point hp5 h y i.1 i.2)) (infinity_point hp5 h y i.1 i.2)

private theorem transfer {U V W : R[X]} {h : K[X]} (he : π₀^2 ∣ U-V)
    (hv : ∃ E : R[X], V = W + π₀*E ∧ E.map ρ = h) :
    ∃ E : R[X], U = W + π₀*E ∧ E.map ρ = h := by
  obtain ⟨E,hE,hm⟩ := hv
  obtain ⟨D,hD⟩ := he
  refine ⟨E + π₀*D, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add'.mp hD, hE, add_assoc, mul_add, pow_two, mul_assoc]
  · simp [hm]

theorem TaylorLaw.affine_rows (h : TaylorLaw A a) (x : Input p r n) (b : Fin r)
    (f g : R[X]) (hf : f.degree < n) (hg : g.degree < n)
    (hh : H x b = fun c => f + C (Reciprocal.lift c) * g) (ht : top x b = g) :
    FirstOrder (p^a) Reciprocal.lift (Reciprocal.weight a) f g (G (A *ᵥ x) b) := by
  constructor
  · intro c
    apply transfer (h.finite x b c)
    rw [hh, ht]
    exact finite_row a n c f g hf hg
  · apply transfer (h.infinity x b)
    rw [hh]
    exact infinity_series_row a f g

def affineLift (f g : Fin r → Fin n → R) : Input p r n :=
  (source Reciprocal.lift r n).symm (fun i =>
    (fun c => f i.1 i.2 + Reciprocal.lift c * g i.1 i.2, g i.1 i.2))

theorem affineLift_H (f g : Fin r → Fin n → R) (b : Fin r) :
    H (affineLift f g) b = fun c => poly (f b) + C (Reciprocal.lift c) * poly (g b) := by
  funext c
  unfold H affineLift
  simp only [LinearEquiv.apply_symm_apply]
  change poly (f b + Reciprocal.lift c • g b) = _
  rw [poly, map_add, Submodule.coe_add, ← smul_eq_C_mul, ← poly_smul]
  rfl

theorem affineLift_top (f g : Fin r → Fin n → R) (b : Fin r) :
    top (affineLift f g) b = poly (g b) := by
  unfold top affineLift
  simp only [LinearEquiv.apply_symm_apply]

/-- The affine input lift uses exactly the coefficients of the kernel
polynomial. No compatibility of an abstract lift with a basis is assumed. -/
theorem TaylorLaw.lift_kernel (h : TaylorLaw A a) (hp5 : 5 ≤ p)
    (v : (A.map ρ).mulVecLin.ker) :
    let u := (h.chart hp5).kernel (by decide) (by omega) v
    red (affineLift (fun b i => Reciprocal.lift (u (b,i) 0))
      (fun b i => Reciprocal.lift (u (b,i) 1))) = v.val := by
  intro u
  apply (source id r n).injective
  funext i
  rw [source_red]
  have hv := (h.chart hp5).affine_spec hp5 v i
  change (∀ b, (source id r n v.val i).1 b = u i 0 + b * u i 1) ∧
    (source id r n v.val i).2 = u i 1 at hv
  apply Prod.ext
  · funext c
    simp only [affineLift, LinearEquiv.apply_symm_apply, Function.comp_apply, map_add, map_mul,
      Reciprocal.lift_red, hv.1]
  · simp only [affineLift, LinearEquiv.apply_symm_apply, Reciprocal.lift_red, hv.2]

theorem TaylorLaw.boundary_formula (h : TaylorLaw A a) (hp5 : 5 ≤ p) (hn : p^a ≤ n)
    (v : (A.map ρ).mulVecLin.ker) (b : Fin r) :
    (h.chart hp5).affineOutput hp5 (boundary (presents_map A) v) b =
      Graded.assemble ((h.chart hp5).affineInput hp5 hn (pow_pos (Fact.out
        (p := Nat.Prime p)).pos a) v b) := by
  let c := h.chart hp5
  let u := c.kernel (by decide) (by omega) v
  let f := fun (b : Fin r) (i : Fin n) => Reciprocal.lift (u (b,i) 0)
  let g := fun (b : Fin r) (i : Fin n) => Reciprocal.lift (u (b,i) 1)
  let x := affineLift f g
  have hx : red x = v.val := h.lift_kernel hp5 v
  have hzero : red (A *ᵥ x) = 0 := by
    rw [presents_map A x, hx]
    exact LinearMap.mem_ker.mp v.property
  obtain ⟨y,hy⟩ := (red_zero_iff _).mp hzero
  have hz := h.affine_rows x b (poly (f b)) (poly (g b)) (poly_degree _) (poly_degree _)
    (affineLift_H f g b) (affineLift_top f g b)
  have hG : G (A *ᵥ x) b = (p : R) • G y b := by
    rw [hy]
    unfold G
    simp only [map_smul]
    rfl
  rw [hG] at hz
  have hm := first_order_moments (Reciprocal.lift_neg hp5) (Reciprocal.weight_neg hp5 a)
    Reciprocal.lift_red (G y b) hz
  have hq := pow_pos (Fact.out (p := Nat.Prime p)).pos a
  rw [boundary_eq (presents_map A) hx hy]
  change (2 * poly (fun i => moments p 1 (target id r n (red y) (b,i)) 0),
    2 * poly (fun i => moments p 1 (target id r n (red y) (b,i)) 1)) =
    Graded.assemble (fun i => (Residues.split p (p^a) n hn hq (fun j => u (b,j) 0) i,
      Residues.split p (p^a) n hn hq (fun j => u (b,j) 1) i))
  rw [read_pair (fun i => target id r n (red y) (b,i)), RawShifts.assemble_eq]
  simp only [target_red]
  simp only [poly_map, f, g, Reciprocal.lift_red] at hm
  exact hm

omit [Fact p.Prime] in
theorem bound (hp5 : 5 ≤ p) (htq : t ≤ p^a) : p^a ≤ p*p^a-t+1 := by
  have h : 2*p^a ≤ p*p^a := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Construct all the data required by the abstract theorem in Appendix A. -/
def TaylorLaw.expansion {A : Square p r (p*p^a-t+1)} (h : TaylorLaw A a)
    (hp5 : 5 ≤ p) (htq : t ≤ p^a) :
    AppendixA.Expansion (presents_map A) r a t where
  input := (h.chart hp5).affineInput hp5 (bound hp5 htq)
    (pow_pos (Fact.out (p := Nat.Prime p)).pos a)
  output := (h.chart hp5).affineOutput hp5
  formula := h.boundary_formula hp5 (bound hp5 htq)

/-- No kernel, quotient, elementary divisor or boundary assumption appears
in the resulting determinant formula. -/
theorem TaylorLaw.valuation {A : Square p r (p*p^a-t+1)} (h : TaylorLaw A a)
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) :
    A.det ≠ 0 ∧ A.det.valuation = 2*r*(p*p^a-t+1) ∧
    ∃ B : Square p r (p*p^a-t+1), B.map (algebraMap R ℚ_[p]) =
      (p : ℚ_[p]) • (A.map (algebraMap R ℚ_[p]))⁻¹ :=
  (AppendixA.elementary_divisors hp5 ht htq (h.expansion hp5 htq)).2

end PaperLean.Untwisted
