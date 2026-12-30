module

public import PaperLean.Agreement
public import PaperLean.FirstShift

/-!
# Local heights from the comparison with the original entries

The same comparison covers the low block, both boundary rows and the
transpose relation at t = 1. The support argument supplies the other
cutoff alternative at t ≥ 2. The only global linear algebra input is the
basis data, which can be obtained from a polynomial action.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix Truncation Connecting
open Untwisted (Ix)
variable {p : ℕ} [hp : Fact p.Prime] {r a t : ℕ}
  {J H : Type*} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
  {h : H → ℕ} {m : J → Fin r × Option (ZMod p)} {l : H → Fin r × Option (ZMod p)}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "N" => (p*p^a-t+1)
local notation "D" => ((p+1)/2)
local notation "L" => Ix p r N
local notation "Ω" => ((L ⊕ J) ⊕ H)
local notation "lo" => (fun i : L => (Sum.inl (Sum.inl i) : Ω))

/-- Appendix A. The entry comparison is required through degree n+1
in the rows and n in the columns. -/
theorem untwisted_height {U B V : Matrix Ω Ω R}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (basis : BasisData U B V (degrees p r N J h) r N)
    (v : Agreement V h m l Reciprocal.lift (fun _ => 1) t) :
    Height U N ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(2*r*N)) := by
  let law := Untwisted.canonical_law p r N a
  let c := law.chart hp5
  let data := (law.expansion hp5 htq).transport (v.low.trans (T_congr hp5 ht htq r))
  have hc : CutoffTest V (degrees p r N J h) N := by
    by_cases ht1 : t = 1
    · subst t
      exact v.symmetry 0 Reciprocal.lift_red (fun b => by simp)
    · exact cutoff_untwisted hp5 (by omega) htq (fun _ => rfl) v.middle data c rfl rfl rfl rfl
  exact basis.untwisted_area hp5 ht htq data
    (row_tests hp5 ht htq (e₀ := 0) (d := 1) (by decide) (Or.inl rfl) (by omega)
      Reciprocal.lift_red (fun b => by simp) c rfl v.middle v.next hc)

/-- Appendix B.2. The exclusion concerns only the boundary rows.
The low-block result Tchi_valuation has no such restriction. -/
theorem quadratic_height {U B V : Matrix Ω Ω R}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (hex : p = 5 → 3 ≤ t)
    (basis : BasisData U B V (degrees p r N J h) r N)
    (v : Agreement V h m l teich chi t) :
    Height U N ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(r*(D+1)*N)) := by
  have hodd := hp.out.eq_two_or_odd
  have hd₀ : 0 < D := by omega
  have hd : D < p-1 := by omega
  let w := weights hp5
  let c := w.chart a r N
  let data := (w.expansion hp5 hd₀ hd ht htq r).transport
    (v.low.trans (Tchi_congr hp5 ht htq r))
  have hc : CutoffTest V (degrees p r N J h) N := by
    by_cases ht1 : t = 1
    · subst t
      exact v.symmetry ((p-1)/2) w.points_red (chi_red hp5)
    · exact cutoff_quadratic hp5 (by omega) htq (fun _ => rfl) v.middle data c
        rfl rfl hd₀ hd rfl rfl
  exact basis.quadratic_area hp5 ht htq data
    (row_tests hp5 ht htq (e₀ := (p-1)/2) hd₀ (Or.inr (by omega)) (by omega)
      w.points_red (chi_red hp5) c rfl v.middle v.next hc)

end PaperLean.LocalMatrix
