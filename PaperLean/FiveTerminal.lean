module

public import PaperLean.FiveBlockAction

/-!
# Terminal columns under the output change of coordinates

The finite charts retain only the coefficient of degree 249.
At infinity, reversal places the terminal data in degrees zero
and one before separation. We also construct the restriction
matrix on the terminal coordinates.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Polynomial Finset Matrix
local notation "S" => ZMod 625
local notation "K" => ZMod 5
variable {a Q n t : ℕ}
local notation "q" => (5^a)
local notation "N" => (length q t)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)

def Terminal (x : Low n → S) : Prop :=
  ∀ (i : Fin n) (c : Point), i.val+2 < n → x (i,c) = 0

theorem terminal_H (n : ℕ) (v : Last → S) :
    Terminal ((H n).map φ *ᵥ v) := by
  intro i c hi
  rw [mulVec, dotProduct]
  apply sum_eq_zero
  rintro ⟨j,b⟩ _
  simp [H, show i.val + 2 ≠ n + j.val by omega]

theorem terminal_finite (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    {x : Low N → S} (hx : Terminal x) (r : Fin q) (c : K) :
    (X : S[X])^249 ∣ series (piece (separate target ht (q_pos a) x) r) (some c) := by
  have hdeg : (X-C (rep c))^(250*q-5) ∣ series (target N x) (some c) := by
    rw [series_target, series_sum, Polynomial.sum_comp]
    apply Finset.dvd_sum
    intro j _
    by_cases h : j.val+2 < N
    · simp [hx j (some c) h]
    have hn := length_eq ht (q_pos a)
    rw [mul_comp, pow_comp, X_comp, ← neg_sub (X : S[X]) (C (rep c)), neg_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by omega : 250*q-5 ≤ j.val)) _) _
  have he := terminal_component (rep_teich c) ha r hdeg
  rw [← separate_series target ht (q_pos a), series_target] at he
  have hd := map_dvd (compRingHom (C (rep c)-X)) he
  have hn : C (rep c)-X-C (rep c) = -(X : S[X]) := by
    rw [sub_right_comm, sub_self, zero_sub]
  simpa only [coe_compRingHom, pow_comp, sub_comp, X_comp, C_comp, hn,
    comp_assoc, sub_sub_cancel, comp_X, Odd.neg_pow (show Odd 249 from ⟨124,rfl⟩), neg_dvd] using hd

theorem terminal_top (ht : t=1 ∨ t=2) (hQ : 0 < Q)
    {x : Low (length Q t) → S} (hx : Terminal x) (r : Fin Q)
    (j : Fin (len t r)) (hj : j.val+2 < len t r) :
    piece (separate target ht hQ x) r (j,none) = 0 := by
  have h := congrArg (fun f : S[X] => f.coeff j.rev.val)
    (separate_series target ht hQ x r none)
  let i : Fin (length Q t) := ⟨j.rev.val*Q+r.val,(component_bound ht r _).mpr j.rev.isLt⟩
  rw [series_coeff, component_coeff, series_coeff _ _ i] at h
  change piece (separate target ht hQ x) r (j.rev.rev,none) = x (i.rev,none) at h
  rw [Fin.rev_rev] at h
  rw [h]
  apply hx
  have hj' : 2 ≤ j.rev.val := by rw [Fin.val_rev]; omega
  have hi : 2 ≤ i.val := le_trans hj' (le_trans (Nat.le_mul_of_pos_right _ hQ)
    (Nat.le_add_right _ _))
  rw [Fin.val_rev]
  omega

theorem terminal_piece (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    {x : Low N → S} (hx : Terminal x) (r : Fin q) :
    Terminal (piece (separate target ht (q_pos a) x) r) := by
  intro i c hi
  cases c with
  | none => exact terminal_top ht (q_pos a) hx r i hi
  | some c =>
    have hl := len_bounds t r
    have he := X_pow_dvd_iff.mp (terminal_finite ht ha hx r c) i.val (by omega)
    rwa [series_coeff] at he

def shrink {n : ℕ} (_hn : 2 ≤ n) (y : Low n → S) (i : Last) : S :=
  y (⟨n+i.1.val-2,by omega⟩,i.2)

theorem shrink_inverse {n : ℕ} (hn : 2 ≤ n) {y : Low n → S} (hy : Terminal y) :
    (H n).map φ *ᵥ shrink hn y = y := by
  funext ⟨i,c⟩
  rw [mulVec, dotProduct]
  by_cases h : i.val+2 < n
  · rw [hy i c h]
    exact sum_eq_zero fun ⟨j,b⟩ _ => by simp [H, show i.val+2 ≠ n+j.val by omega]
  let j : Fin 2 := ⟨i.val+2-n,by omega⟩
  have he : i.val+2 = n+j.val := by dsimp [j]; omega
  rw [sum_eq_single_of_mem (j,c) (mem_univ _)]
  · simp only [Matrix.map_apply, H, of_apply, he, and_self, ite_true, map_one, one_mul, shrink]
    congr 2
    exact Fin.ext (by dsimp; omega)
  · rintro ⟨l,b⟩ _ hne
    have hne' : ¬ (i.val+2=n+l.val ∧ c=b) := by
      rintro ⟨hl,hc⟩
      exact hne (Prod.ext (Fin.ext (show l.val = j.val by omega)) hc.symm)
    simp only [Matrix.map_apply, H, of_apply, ite_eq_right hne', map_zero, zero_mul]

theorem len_two (t : ℕ) (r : Fin Q) : 2 ≤ len t r :=
  le_trans (by decide) (len_bounds t r).1

def restrictTerminal (Q t : ℕ) : (ComponentLow Q t → S) →ₗ[S] (ComponentLast Q → S) where
  toFun v x := shrink (len_two t x.1) (piece v x.1) x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_inverse (ht : t=1 ∨ t=2) (ha : 4 ≤ a)
    {x : Low N → S} (hx : Terminal x) :
    componentH q t *ᵥ restrictTerminal q t (separate target ht (q_pos a) x) =
      separate target ht (q_pos a) x := by
  funext ⟨r,i⟩
  rw [componentH, component_action]
  exact congrFun (shrink_inverse (len_two t r) (terminal_piece ht ha hx r)) i

def terminalMatrix (ht : t=1 ∨ t=2) (hQ : 0 < Q) : Matrix (ComponentLast Q) Last S :=
  LinearMap.toMatrix' (restrictTerminal Q t) *
    (coordinates (separate target ht hQ)).forward * (H (length Q t)).map φ

theorem reassembly_terminal (ht : t=1 ∨ t=2) (ha : 4 ≤ a) :
    (H N).map φ = (coordinates (separate target ht (q_pos a)).symm).forward *
      (componentH q t * terminalMatrix ht (q_pos a)) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  simp only [terminalMatrix, ← mulVec_mulVec, coordinates, LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_coe]
  rw [restrict_inverse ht ha (terminal_H _ _), LinearEquiv.symm_apply_apply]

/-- All five comparisons in the exceptional reassembly. -/
def reassembly (ht : t=1 ∨ t=2) (ha : 4 ≤ a) : Reassembly q t where
  input := coordinates (separate source ht (q_pos a))
  output := coordinates (separate target ht (q_pos a)).symm
  U := LinearMap.toMatrix' (correction t (q_pos a))
  P := LinearMap.toMatrix' (distribute q t)
  D := LinearMap.toMatrix' (readTail q t)
  «N» := terminalMatrix ht (q_pos a)
  support := correction_support _ _
  low := reassembly_low ht ha
  extra := reassembly_extra ht ha
  omitted := reassembly_omitted ht ha
  corner := reassembly_corner ht ha
  terminal := reassembly_terminal ht ha

end PaperLean.Five.System
