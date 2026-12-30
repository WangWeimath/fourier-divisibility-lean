module

public import PaperLean.PolynomialEntries
public import PaperLean.LocalHeights

/-!
# Heights from a nonnegative weight action

The hypotheses describe the original basis change and the coefficients
of the signed polynomial action through the cutoff. The character is
determined by the weight. All Taylor, lifting and boundary row identities
are consequences of these hypotheses.
-/

@[expose] public section
noncomputable section
namespace PaperLean.LocalMatrix

open Matrix Truncation
open Untwisted (Ix)
variable {p : ℕ} [hp : Fact p.Prime] {r n a t κ k : ℕ}
  {J H : Type*} {h : H → ℕ}
  {m : J → Fin r × Option (ZMod p)} {l : H → Fin r × Option (ZMod p)}
  {u χ : ZMod p → ℤ_[p]}
local notation "K" => ZMod p
local notation "R" => ℤ_[p]
local notation "ρ₂" => (PadicInt.toZModPow (p := p) 2)
local notation "N" => (p*p^a-t+1)
local notation "D" => ((p+1)/2)
local notation "Ω" => ((Ix p r N ⊕ J) ⊕ H)

def PositiveAgreement
    (V : Matrix ((Ix p r n ⊕ J) ⊕ H) ((Ix p r n ⊕ J) ⊕ H) R)
    (h : H → ℕ) (m : J → Fin r × Option K) (l : H → Fin r × Option K)
    (u : K → R) (κ : ℕ) : Prop :=
  ∀ i j, degrees p r n J h i ≤ n+1 → degrees p r n J h j ≤ n →
    let x := address n h m l i
    let y := address n h m l j
    ρ₂ (V i j) = if x.1 = y.1 then
      ρ₂ ((positive u κ x.2.2 y.2.2 y.2.1).coeff x.2.1) else 0

omit hp in
theorem address_degree (i : ((Ix p r n ⊕ J) ⊕ H)) :
    (address n h m l i).2.1 = degrees p r n J h i := by
  rcases i with ((_ | _) | _) <;> rfl

theorem PositiveAgreement.agreement {V : Matrix Ω Ω R}
    (v : PositiveAgreement V h m l u κ)
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (hn : N ≤ κ)
    (hw : p^(a+3) ∣ κ+t) (hk : (κ+t) % (p-1) = k)
    (hu : ∀ b, PadicInt.toZMod (u b) = b)
    (hc : ∀ z, ρ₂ (χ z) = Pairing.lift (z^k)) : Agreement V h m l u χ t := by
  intro i j hi hj
  have hp' := (lengths hp5 ht htq).1
  have hi' : (address N h m l i).2.1 ≤ p^(a+1)+1 := by rw [address_degree]; omega
  have hj' : (address N h m l j).2.1 ≤ κ := by rw [address_degree]; omega
  rw [v i j hi hj, positive_entry hp5 hw hk ht hj' hi' hu hc]

omit hp in
theorem weight_dvd (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a)
    (hw : p^(a+3) ∣ κ+t) : p ∣ κ-(N-1) := by
  have hP := (lengths hp5 ht htq).2
  rw [show κ-(N-1) = κ+t-p^(a+1) by omega]
  exact Nat.dvd_sub ((dvd_pow_self p (by omega)).trans hw) (dvd_pow_self p (by omega))

variable [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

theorem untwisted_weight_height {U B V : Matrix Ω Ω R}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (hn : N ≤ κ)
    (hw : p^(a+3) ∣ κ+t) (hk : p-1 ∣ κ+t)
    (act : PolynomialAction B (degrees p r N J h) κ) (unit : IsUnit B.det)
    (eqn : B * U = diagonal (fun i => (p : R)^(degrees p r N J h i)) * V)
    (v : PositiveAgreement V h m l Reciprocal.lift κ) :
    Height U N ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(2*r*N)) := by
  exact untwisted_height hp5 ht htq
    (basis_of_action act (weight_dvd hp5 ht htq hw) unit eqn)
    (v.agreement hp5 ht htq hn hw (Nat.mod_eq_zero_of_dvd hk) Reciprocal.lift_red
      (fun _ => by simp))

theorem quadratic_weight_height {U B V : Matrix Ω Ω R}
    (hp5 : 5 ≤ p) (ht : 1 ≤ t) (htq : t ≤ p^a) (hex : p = 5 → 3 ≤ t) (hn : N ≤ κ)
    (hw : p^(a+3) ∣ κ+t) (hk : (κ+t) % (p-1) = (p-1)/2)
    (act : PolynomialAction B (degrees p r N J h) κ) (unit : IsUnit B.det)
    (eqn : B * U = diagonal (fun i => (p : R)^(degrees p r N J h i)) * V)
    (v : PositiveAgreement V h m l teich κ) :
    Height U N ((↑((p+1)*r * (N*(N+1)/2)) : ℤ) - ↑(r*(D+1)*N)) := by
  exact quadratic_height hp5 ht htq hex
    (basis_of_action act (weight_dvd hp5 ht htq hw) unit eqn)
    (v.agreement hp5 ht htq hn hw hk (weights hp5).points_red (chi_sq hp5))

end PaperLean.LocalMatrix
