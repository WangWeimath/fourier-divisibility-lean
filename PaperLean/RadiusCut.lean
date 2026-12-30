module

public import PaperLean.HeightCongruence
public import PaperLean.GaussProduct

/-!
# Truncating a polynomial operator at finite precision

Projecting onto any set of rows above which the matrix vanishes
modulo p^m preserves the reversed characteristic polynomial at that
precision. A row weight equal to the degree gives a cutoff independent
of the ambient polynomial weight.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Radius

open Matrix Finset Truncation Polynomial

variable {p : ℕ} [hp : Fact p.Prime]
local notation "O" => ℤ_[p]
local notation "K" => ZMod p
local notation "ρ" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {s m h : ℕ} {x y : ℤ}

local notation "π" => (PadicInt.toZModPow (p := p) m)
local notation "πX" => (Polynomial.mapRingHom π)

theorem project (A : Matrix I I O) (e : J ↪ I)
    (ho : ∀ i, i ∉ Set.range e → ∀ j, (p : O)^m ∣ A i j) :
    πX A.charpolyRev = πX (A.submatrix e e).charpolyRev := by
  let P : Matrix I J (ZMod (p^m)) := Matrix.of fun i j => if i=e j then 1 else 0
  let B := (A.map π).submatrix e id
  have ha : A.map π = P*B := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hi
      rw [sum_eq_single_of_mem k (mem_univ _)]
      · simp [P,B]
      · intro l _ hl
        simp [P, hl.symm]
    · have hz := (Ideal.mem_span_singleton.mpr (ho i hi j))
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker] at hz
      rw [Matrix.map_apply,hz]
      exact (sum_eq_zero fun k _ => by simp [P, show i ≠ e k from fun h => hi ⟨k,h.symm⟩]).symm
  have hb : (A.submatrix e e).map π = B*P := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,sum_eq_single_of_mem (e j) (mem_univ _)]
    · simp [P,B]
    · intro l _ hl
      simp [P,hl]
  rw [map_rev,map_rev,ha,hb,charpolyRev,charpolyRev,Matrix.map_mul,Matrix.map_mul,
    ← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul]

abbrev Rect (I : Type*) (n : ℕ) := I × Fin n

def deg {n : ℕ} (i : Rect I n) := i.2.val

def precision (d s : ℕ) := d * ((s+1)*(s+1)) * s

theorem degree_cost (I : Type*) [Fintype I] (n s : ℕ) :
    Cost (deg : Rect I n → ℕ) (s+1) * s ≤ precision (Fintype.card I) s := by
  have h : ∑ j : Fin n, (s+1-j.val) ≤ (s+1)*(s+1) := by
    rw [Fin.sum_univ_eq_sum_range]
    have hh : (∑ j ∈ range n, (s+1-j)) =
        ∑ j ∈ range (min n (s+1)), (s+1-j) := by
      symm
      apply sum_subset (range_mono (min_le_left _ _))
      intro j hj hnot
      rw [mem_range] at hj hnot
      omega
    rw [hh]
    calc
      _ ≤ ∑ _ ∈ range (min n (s+1)), (s+1) := sum_le_sum fun j _ => Nat.sub_le _ _
      _ ≤ _ := by rw [sum_const, card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ (min_le_right _ _)
  simp only [Cost, deg, Fintype.sum_prod_type, sum_const, card_univ, smul_eq_mul, precision]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

variable {n l : ℕ}

/-- The embedding of coefficients of degree below l. -/
def initial (I : Type*) (hl : l ≤ n) : Rect I l ↪ Rect I n :=
  ⟨fun i => (i.1,Fin.castLE hl i.2),by
    rintro ⟨i,j⟩ ⟨k,t⟩ he
    simpa using he⟩

def cut (A : Matrix (Rect I n) (Rect I n) O) (hl : l ≤ n) :=
  A.submatrix (initial I hl) (initial I hl)

theorem cut_height {A : Matrix (Rect I n) (Rect I n) O}
    (ha : RowsAt A deg) (hl : l ≤ n)
    (hprec : precision (Fintype.card I) s ≤ l) :
    Height A s x ↔ Height (cut A hl) s x := by
  have hb : RowsAt (cut A hl) deg := fun i j => ha _ _
  have hc := project (m := l) A (initial I hl) (by
    intro i hi j
    have hh : l ≤ i.2.val := by
      by_contra! he
      exact hi ⟨(i.1,⟨i.2.val,he⟩),rfl⟩
    exact (pow_dvd_pow _ hh).trans (ha i j))
  have hn := (degree_cost I n s).trans hprec
  have hj := (degree_cost I l s).trans hprec
  exact ⟨transfer ha hb hn hj hc,transfer hb ha hj hn hc.symm⟩

/-- At fixed dimension, even the trivial row bounds suffice. -/
theorem close {A B : Matrix I I O}
    (hm : Fintype.card I * (s+1)*s ≤ m)
    (he : πX A.charpolyRev = πX B.charpolyRev) (hx : Height A s x) : Height B s x := by
  have ha : RowsAt A (fun _ => 0) := fun _ _ => by simp
  have hb : RowsAt B (fun _ => 0) := fun _ _ => by simp
  have hh : Cost (fun _ : I => 0) (s+1)*s ≤ m := by simpa [Cost] using hm
  exact transfer ha hb hh hh he hx

end PaperLean.Radius
