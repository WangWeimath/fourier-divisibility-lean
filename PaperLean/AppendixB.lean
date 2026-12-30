module

public import PaperLean.Cutoff
public import PaperLean.QuadraticShort
import Mathlib.Tactic.Ring

/-!
# Quadratic loss for D = P

Use the triangular comparison with the finite Taylor systems as input.
Only the translation recurrence and the entry M₀ = 1 are required for
the constant antidiagonal. No rank or invertibility assumptions on
the connecting map or its associated graded maps are needed.
-/
@[expose] public section
noncomputable section
namespace PaperLean.AppendixB

open Matrix Polynomial Module Finset Connecting Truncation Quadratic
variable {p : ℕ} [Fact p.Prime] {d q r t : ℕ}
local notation "K" => ZMod p
local notation "Rₚ" => ℤ_[p]
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

abbrev Layers (p d q n : ℕ) [Fact p.Prime] :=
  (i : Fin q) → Fin (d+1) → degreeLT (ZMod p) ((n-1-i.val)/q+1)

local instance finitePoly (m : ℕ) : Module.Finite K (degreeLT K m) :=
  Module.Finite.equiv (degreeLTEquiv K m).symm

theorem dimension (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ q) (r d : ℕ) :
    finrank K (Fin r → Layers p d q (p*q-t+1)) = r*(d+1)*(p*q-t+1) := by
  have h (m : ℕ) : finrank K (degreeLT K m) = m := by
    rw [(degreeLTEquiv K m).finrank_eq]; simp
  unfold Layers
  simp only [finrank_pi_fintype, h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_sum, AppendixA.lengths hp5 ht htq]
  ring

def system (n d : ℕ) (M : ℕ → K) (f : Fin (d+1) → K[X]) (k : Fin (d+1)) : K[X] :=
  if n=p then ∑ j, column d j.val k.val M (f j)
  else ∑ j, shortColumn d j.val k.val M (f j)

theorem layer_kernel (hd₀ : 0 < d) (hd : d < p-1) {n : ℕ} (hn : n=p ∨ n=p-1)
    (M : ℕ → K) (h0 : M 0 = 1)
    (hr : ∀ i < d, ((i+1 : ℕ) : K) * M i + ((d-i : ℕ) : K) * M (i+1) = 0)
    (f : Fin (d+1) → degreeLT K n) (hz : system n d M (fun j => (f j).val) = 0) :
    f = 0 := by
  have h2 := Fact.out (p := Nat.Prime p) |>.two_le
  have hf (j) : (f j).val.natDegree < n := by
    by_cases h : (f j).val = 0
    · rw [h, natDegree_zero]; omega
    exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp (f j).property)
  have he : (fun j => (f j).val) = 0 := by
    rcases hn with h|h
    · subst n
      apply (Graded.anti_bijective hd₀ hd K[X]).1
      funext k
      have hh := congrFun hz k
      rw [system, ite_eq_left rfl, full_formula hd k M h0 hr _ hf] at hh
      simpa using hh
    · subst n
      apply short_formula hd₀ hd M h0 hr _ hf
      intro k
      have hh := congrFun hz k
      rw [system, ite_eq_right (by omega)] at hh
      exact hh
  exact funext fun j => Subtype.ext (congrFun he j)

variable {I J H : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ_[p]}
  {F : (I → ZMod p) →ₗ[ZMod p] (I → ZMod p)}

structure Expansion (hA : Presents A F) (r d q t : ℕ) where
  input : F.ker ≃ₗ[K] (Fin r → Layers p d q (p*q-t+1))
  output : ((I → K) ⧸ F.range) →ₗ[K] (Fin r → Fin q → Fin (d+1) → K[X])
  M : ℕ → K
  first : M 0 = 1
  translation : ∀ i < d, ((i+1 : ℕ) : K) * M i + ((d-i : ℕ) : K) * M (i+1) = 0
  formula : ∀ v b i, (∀ l, i < l → input v b l = 0) →
    output (boundary hA v) b i =
      system ((p*q-t+1-1-i.val)/q+1) d M (fun j => (input v b i j).val)

variable {hA : Presents A F}

omit [DecidableEq I] in
theorem inverse_below (hp5 : 5 ≤ p) (hd₀ : 0 < d) (hd : d < p-1)
    (ht : 1 ≤ t) (htq : t ≤ q) (data : Expansion hA r d q t) (v : F.ker)
    (b : Fin r) (s : ℕ) (h : ∀ i : Fin q, s ≤ i.val → data.output (boundary hA v) b i = 0) :
    ∀ i : Fin q, s ≤ i.val → data.input v b i = 0 := by
  classical
  intro i hi
  by_contra hz
  let T := univ.filter fun j : Fin q => data.input v b j ≠ 0
  have hh : i ∈ T := mem_filter.mpr ⟨mem_univ _,hz⟩
  let l := T.max' ⟨i,hh⟩
  have htop : data.input v b l ≠ 0 := (mem_filter.mp (T.max'_mem ⟨i,hh⟩)).2
  have hsl : s ≤ l.val := hi.trans (show i ≤ l from T.le_max' _ hh)
  have hzero (j : Fin q) (hj : l < j) : data.input v b j = 0 := by
    by_contra hn
    exact hj.not_ge (T.le_max' j (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have he := h l hsl
  rw [data.formula v b l hzero] at he
  apply htop
  apply layer_kernel hd₀ hd _ data.M data.first data.translation _ he
  rw [Nat.add_sub_cancel, Graded.layer_size hp5 ht htq l.isLt]
  split <;> simp

omit [DecidableEq I] in
theorem expansion_injective (hp5 : 5 ≤ p) (hd₀ : 0 < d) (hd : d < p-1)
    (ht : 1 ≤ t) (htq : t ≤ q) (data : Expansion hA r d q t) :
    Function.Injective (boundary hA) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply data.input.injective
  rw [map_zero]
  funext b i
  exact inverse_below hp5 hd₀ hd ht htq data v b 0 (by rw [hv,map_zero]; intros; rfl)
    i (Nat.zero_le _)

/-- For the quadratic character take d = (p+1)/2 and q = P/p. -/
theorem exact_loss [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ q) (data : Expansion hA r ((p+1)/2) q t)
    (rows : Rows p I J H) (hB : IsUnit rows.B.det) (hE : IsUnit rows.E.det)
    (hz : (∃ V₀, rows.V = A * V₀) ∨ rows.Y.map ρ * rows.L.map ρ = 0) :
    A.det ≠ 0 ∧ A.det.valuation = r*((p+1)/2+1)*(p*q-t+1) ∧
    GaussExact (original rows A).det (r*((p+1)/2+1)*(p*q-t+1)) := by
  have hi := expansion_injective hp5 (by omega) (by omega) ht htq data
  rw [← dimension hp5 ht htq, ← data.input.finrank_eq]
  exact local_loss rows hA hi hB hE hz

end PaperLean.AppendixB
