module

public import PaperLean.FiveReassembly
public import PaperLean.Bases
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Interleaving the component coordinates

At each point the ordinary coefficient of degree jQ+r goes to
coefficient j of component r. Applying the two Taylor coordinate
changes before and after this permutation gives the input and output
maps in the original monomial coordinates.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System

open Matrix Polynomial
open PaperLean.Coordinates (poly poly_coeff poly_sum poly_degree atFinite substitute
  substitute_poly)
local notation "S" => ZMod 625
local notation "K" => ZMod 5

variable {Q n t : ℕ}

/-- A full component has length 250 and a short component has length 249. -/
abbrev len (t : ℕ) (r : Fin Q) := length 1 (componentType t r)

theorem len_cases (t : ℕ) (r : Fin Q) :
    len t r = if t=2 ∧ r.val+1=Q then 249 else 250 := component_length _ _

theorem len_bounds (t : ℕ) (r : Fin Q) : 249 ≤ len t r ∧ len t r ≤ 250 := by
  rw [len_cases]
  split <;> decide

theorem length_eq (ht : t = 1 ∨ t = 2) (hQ : 0 < Q) : length Q t + t = 250*Q+1 := by
  unfold length
  omega

theorem len_eq (t : ℕ) (r : Fin Q) : len t r + componentType t r = 251 := by
  unfold len componentType
  split <;> decide

theorem component_bound (ht : t = 1 ∨ t = 2) (r : Fin Q) (j : ℕ) :
    j*Q+r.val < length Q t ↔ j < len t r := by
  rw [len, component_length]
  exact component_index ht _ _

/-- Exponent of the first term from component r in the infinity chart. -/
def offset (t : ℕ) (r : Fin Q) := length Q t - 1 - (r.val+(len t r-1)*Q)

theorem offset_eq (ht : t = 1 ∨ t = 2) (r : Fin Q) :
    offset t r + (len t r-1)*Q + r.val = length Q t-1 := by
  have hl := len_bounds t r
  have h := (component_bound ht r (len t r-1)).mpr (by omega)
  unfold offset
  omega

theorem offset_lt (ht : t = 1 ∨ t = 2) (r : Fin Q) : offset t r < Q := by
  have h := (component_bound ht r (len t r)).not.mpr (lt_irrefl _)
  have he := offset_eq ht r
  have hl := len_bounds t r
  rw [show len t r = len t r - 1 + 1 by omega, Nat.add_mul, one_mul] at h
  omega

theorem offset_extra (ht : t = 1 ∨ t = 2) (r : Fin Q) :
    offset t r + Q*len t r = length Q t + (Q-1-r.val) := by
  have he := offset_eq ht r
  have hn := length_eq ht (Nat.zero_lt_of_lt r.isLt)
  have hl := len_bounds t r
  rw [Nat.mul_comm, show len t r = len t r - 1 + 1 by omega, Nat.add_mul, one_mul]
  omega

/-- Reindex the low coordinates, including the possible short component. -/
def interleave (ht : t = 1 ∨ t = 2) (hQ : 0 < Q) :
    ComponentLow Q t ≃ Low (length Q t) where
  toFun x := (⟨x.2.1.val*Q+x.1.val,(component_bound ht x.1 _).mpr x.2.1.isLt⟩,x.2.2)
  invFun x :=
    let r : Fin Q := ⟨x.1.val % Q, Nat.mod_lt _ hQ⟩
    ⟨r, ⟨x.1.val/Q,(component_bound ht r _).mp (by
      dsimp [r]
      rw [Nat.div_add_mod' x.1.val Q]
      exact x.1.isLt)⟩,x.2⟩
  left_inv x := by
    rcases x with ⟨r,j,b⟩
    dsimp
    have h₁ : (j.val*Q+r.val)%Q = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have h₂ : (j.val*Q+r.val)/Q = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt r.isLt, zero_add]
    apply Sigma.ext (Fin.ext h₁)
    have aux {r₁ r₂ : Fin Q} (hr : r₁ = r₂)
        (j₁ : Fin (len t r₁)) (j₂ : Fin (len t r₂)) (hj : j₁.val = j₂.val) :
        HEq (j₁,b) (j₂,b) := by
      subst r₂
      rw [Fin.ext hj]
    exact aux (Fin.ext h₁) _ _ h₂
  right_inv x := by
    refine Prod.ext ?_ rfl
    exact Fin.ext (Nat.div_add_mod' x.1.val Q)

/-- A pointwise linear change of coordinates within each degree range. -/
def adapt (n : ℕ) (e : Point → ((Fin n → S) ≃ₗ[S] (Fin n → S))) :
    (Low n → S) ≃ₗ[S] (Low n → S) where
  toFun v i := e i.2 (fun k => v (k,i.2)) i.1
  invFun w i := (e i.2).symm (fun k => w (k,i.2)) i.1
  left_inv v := by funext i; exact congrFun ((e i.2).symm_apply_apply (fun k => v (k,i.2))) i.1
  right_inv w := by funext i; exact congrFun ((e i.2).apply_symm_apply (fun k => w (k,i.2))) i.1
  map_add' v w := by
    funext i
    exact congrFun (map_add (e i.2) (fun k => v (k,i.2)) (fun k => w (k,i.2))) i.1
  map_smul' s v := by
    funext i
    exact congrFun (map_smul (e i.2) s (fun k => v (k,i.2))) i.1

def source (n : ℕ) : (Low n → S) ≃ₗ[S] (Low n → S) :=
  adapt n fun c => match c with
    | some b => (PaperLean.Coordinates.reverse S n).trans (atFinite (rep b) n)
    | none => LinearEquiv.refl _ _

def target (n : ℕ) : (Low n → S) ≃ₗ[S] (Low n → S) :=
  adapt n fun c => match c with
    | some b => atFinite (rep b) n
    | none => PaperLean.Coordinates.reverse S n

abbrev Adaptation := (n : ℕ) → (Low n → S) ≃ₗ[S] (Low n → S)

def piece (x : ComponentLow Q t → S) (r : Fin Q) : Low (len t r) → S :=
  fun j => x ⟨r,j⟩

def parallel (f : Adaptation) (Q t : ℕ) :
    (ComponentLow Q t → S) ≃ₗ[S] (ComponentLow Q t → S) where
  toFun x i := f _ (piece x i.1) i.2
  invFun x i := (f _).symm (piece x i.1) i.2
  left_inv x := by funext i; exact congrFun ((f _).symm_apply_apply (piece x i.1)) i.2
  right_inv x := by funext i; exact congrFun ((f _).apply_symm_apply (piece x i.1)) i.2
  map_add' x y := by
    funext i
    exact congrFun (map_add (f _) (piece x i.1) (piece y i.1)) i.2
  map_smul' s x := by
    funext i
    exact congrFun (map_smul (f _) s (piece x i.1)) i.2

def separate (f : Adaptation) (ht : t = 1 ∨ t = 2) (hQ : 0 < Q) :
    (Low (length Q t) → S) ≃ₗ[S] (ComponentLow Q t → S) :=
  (f _).trans ((LinearEquiv.funCongrLeft S S (interleave ht hQ)).trans
    (parallel f Q t).symm)

/-- Polynomial in the ordinary coefficient coordinates at one point. -/
def series (x : Low n → S) (b : Point) := poly fun j => x (j,b)

theorem series_coeff (x : Low n → S) (b : Point) (j : Fin n) :
    (series x b).coeff j.val = x (j,b) := poly_coeff _ _

theorem series_sum (x : Low n → S) (b : Point) :
    series x b = ∑ j : Fin n, C (x (j,b)) * X^j.val := poly_sum _

theorem series_degree (x : Low n → S) (b : Point) : (series x b).degree < n := poly_degree _

theorem separate_series (f : Adaptation) (ht : t = 1 ∨ t = 2) (hQ : 0 < Q)
    (x : Low (length Q t) → S) (r : Fin Q) (b : Point) :
    series (f _ (piece (separate f ht hQ x) r)) b = component r (series (f _ x) b) := by
  ext j
  by_cases hj : j < len t r
  · let l : Fin (len t r) := ⟨j,hj⟩
    let i : ComponentLow Q t := ⟨r,l,b⟩
    rw [component_coeff]
    have h := congrFun ((parallel f Q t).apply_symm_apply
      (fun i => f _ x (interleave ht hQ i))) i
    exact (series_coeff _ b l).trans (h.trans (series_coeff _ b (interleave ht hQ i).1).symm)
  · rw [(degree_lt_iff_coeff_zero _ _).mp (series_degree _ _) j (by omega), component_coeff]
    exact ((degree_lt_iff_coeff_zero _ _).mp (series_degree _ _) _
      (le_of_not_gt (mt (component_bound ht r j).mp hj))).symm

theorem join_series (f : Adaptation) (ht : t = 1 ∨ t = 2) (hQ : 0 < Q)
    (x : Low (length Q t) → S) (b : Point) :
    series (f _ x) b =
      ∑ r : Fin Q, embed Q r.val (series (f _ (piece (separate f ht hQ x) r)) b) := by
  simp_rw [separate_series]
  exact (sum_component hQ _).symm

end PaperLean.Five.System
