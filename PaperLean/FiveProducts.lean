module

public import PaperLean.FiveIndex
public import PaperLean.PackedArithmetic

/-!
# From packed congruences to matrix equations

The four identities are over Z/625. Only the products by 125 and
25 are required for the extra and terminal blocks. They are checked
modulo 5 and 25 before multiplying by the indicated scalars.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Five.System.Check

open Packed Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "S" => ZMod 625
local notation "φ" => (PadicInt.toZModPow (p := 5) 4 : ℤ_[5] →+* ZMod 625)
variable {t n : ℕ} {b y : Table}

/-- The square witness in degree-major order. -/
def inverseMatrix (n : ℕ) (b : Table) : Matrix (Low n) (Low n) S :=
  Matrix.of fun i j => digit (b.get (index n i).val) (index n j).val

/-- The omitted-row witness is stored in transposed order. -/
def rowMatrix (n : ℕ) (y : Table) : Matrix Omitted (Low n) S :=
  Matrix.of fun i j => digit (y.get (index n j).val) (index 5 i).val

private theorem size_bound (hn : n ≤ 250) : 6*n*(625*2^10) < radix := by
  unfold radix
  omega

private theorem test {f : ℕ → Bool} {n i : ℕ} (h : Holds f 0 n) (hi : i < n) :
    f i = true := h i (Nat.zero_le _) (by omega)

private theorem mat_index {t n d : ℕ} (ht : 1 ≤ t) (i : Low d) (j : Low n) :
    (mat t (index d i).val (index n j).val : S) = φ (entry t i.1.val i.2 j.1.val j.2) :=
  mat_eq ht _ _ _ _

theorem Verified.inverse_eq (h : Verified t (6*n) b y) (ht : 1 ≤ t) (hn : n ≤ 250) :
    (Matrix.of fun i j : Low n => φ (entry t i.1.val i.2 j.1.val j.2)) *
      inverseMatrix n b = (25 : S) • (1 : Matrix (Low n) (Low n) S) := by
  apply Matrix.ext
  intro i j
  have hd (k : ℕ) (_ : k < 6*n) : digit (single (index n i).val 25) k < 1024 := by
    rw [digit_single _ _ (by decide : 25 < radix)]
    split <;> decide
  have hr := row_product (m := 625) (w := 22) (by decide) (by decide)
    (size_bound hn) (fun k _ => (mat_lt t (index n i).val k).le)
    (g := b.get) (fun k hk => test (f := bounded (6*n) b) h.b_bound hk) (by decide) hd
    (test (f := inverseRow t (6*n) b) h.inverse (index n i).isLt) (index n j).isLt
  rw [← (index n).sum_comp, digit_single _ _ (by decide : 25 < radix)] at hr
  simp only [mat_index ht, Fin.val_inj, Equiv.apply_eq_iff_eq] at hr
  rw [Matrix.mul_apply]
  simpa [inverseMatrix, Matrix.one_apply, eq_comm] using hr

private theorem pack_bound (f : ℕ → ℕ) (hf : ∀ j, f j < 625) (j : ℕ) (hj : j < 30) :
    digit (pack 30 f) j < 1024 := by
  rw [digit_pack _ (fun k _ => (hf k).trans (by decide)) hj]
  exact (hf j).trans (by decide)

theorem Verified.rows_eq (h : Verified t (6*n) b y) (ht : 1 ≤ t) (hn : n ≤ 250) :
    rowMatrix n y * (Matrix.of fun i j : Low n => φ (entry t i.1.val i.2 j.1.val j.2)) =
      Matrix.of fun (i : Omitted) (j : Low n) => φ (entry t (n+i.1.val) i.2 j.1.val j.2) := by
  apply Matrix.ext
  intro i j
  have hj := (index n j).isLt
  have hc := test h.omitted (by omega : (index n j).val < 6*n+6)
  simp only [omittedRow, cond_eq_ite, Nat.ble_eq, ite_eq_right (not_le.mpr hj)] at hc
  have hd : (index 5 i).val < 30 := (index 5 i).isLt
  have hr := row_product (m := 625) (w := 22) (by decide) (by decide)
    (size_bound hn) (f := fun k => mat t k (index n j).val) (fun k _ => (mat_lt _ _ _).le)
    (g := y.get) (fun k hk => test (f := bounded 30 y) h.y_bound hk) (by decide)
    (pack_bound _ (fun k => mat_lt t (6*n+k) (index n j).val)) hc hd
  rw [← (index n).sum_comp, digit_pack _ (fun k _ => (mat_lt _ _ _).trans (by decide)) hd,
    index_val i, ← idx_shift, index_val j, mat_eq ht] at hr
  rw [Matrix.mul_apply]
  simpa only [rowMatrix, Matrix.of_apply, index_val, mat_eq ht, mul_comm] using hr

/-- A congruence modulo m, multiplied by the complementary factor. -/
private theorem lift_congr {m u : ℕ} (hm : u * m = 625) {x z : S}
    (h : ZMod.castHom (show m ∣ 625 from ⟨u, by rw [Nat.mul_comm,hm]⟩) (ZMod m) x =
         ZMod.castHom (show m ∣ 625 from ⟨u, by rw [Nat.mul_comm,hm]⟩) (ZMod m) z) :
    (u : S)*x = (u : S)*z := by
  rw [← sub_eq_zero, ← mul_sub]
  rw [← sub_eq_zero, ← map_sub] at h
  rw [← ZMod.natCast_zmod_val (x-z)] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact (show 625 ∣ u*m from dvd_of_eq hm.symm).trans (Nat.mul_dvd_mul_left u h)

theorem Verified.extra_eq (h : Verified t (6*n) b y) (ht : 1 ≤ t) (hn : n ≤ 250) :
    rowMatrix n y * ((125 : S) •
      (Matrix.of fun (i : Low n) (c : Point) => φ (entry t i.1.val i.2 n c))) =
      (125 : S) • (Matrix.of fun (i : Omitted) (c : Point) =>
        φ (entry t (n+i.1.val) i.2 n c)) := by
  rw [Matrix.mul_smul]
  apply Matrix.ext
  intro i c
  let j := idx n c
  have hj : 6*n ≤ j ∧ j < 6*n+6 := by
    have := number_lt c
    unfold j idx
    omega
  have hc := test h.omitted hj.2
  simp only [omittedRow, cond_eq_ite, Nat.ble_eq, ite_eq_left hj.1] at hc
  have hd : (index 5 i).val < 30 := (index 5 i).isLt
  let target := fun k => mat t (6*n+k) j % 5
  have hl (k : ℕ) : target k < 625 :=
    lt_trans (Nat.mod_lt _ (by decide : 0 < 5)) (by decide)
  have hr := row_product (m := 5) (w := 29) (by decide) (by decide)
    (size_bound hn) (f := fun k => mat t k j) (fun k _ => (mat_lt _ _ _).le)
    (g := y.get) (fun k hk => test (f := bounded 30 y) h.y_bound hk) (by decide)
    (pack_bound target hl) hc hd
  rw [← (index n).sum_comp, digit_pack _ (fun k _ => (hl k).trans (by decide)) hd] at hr
  unfold target j at hr
  rw [ZMod.natCast_mod, index_val, ← idx_shift] at hr
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, rowMatrix]
  apply lift_congr (m := 5) (u := 125) (by decide)
  simp only [index_val, ← mat_eq ht, map_sum, map_mul, map_natCast]
  simpa only [index_val, mul_comm] using hr

theorem Verified.terminal_eq (h : Verified t (6*n) b y) (hn : 2 ≤ n) :
    rowMatrix n y * ((25 : S) • (H n).map φ) = 0 := by
  rw [Matrix.mul_smul]
  apply Matrix.ext
  intro i j
  let k : Low n := (⟨n-2+j.1.val, by omega⟩, j.2)
  have hk : (index n k).val = 6*n-12+(index 2 j).val := by
    rw [index_val, index_val]
    simp only [k,idx]
    omega
  have ht := test h.terminal (show (index 2 j).val < 12 from (index 2 j).isLt)
  change compareRows 25 27 30 (y.get (6*n-12+(index 2 j).val)) 0 = true at ht
  rw [← hk] at ht
  have hr := compare_sound ht (by decide) (by decide) (fun d _ => by simp [digit])
    (show (index 5 i).val < 30 from (index 5 i).isLt)
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · have he : k.1.val+2 = n+j.1.val := by simp only [k]; omega
    have ha : (H n).map φ k j = 1 := by simp [H, he, show k.2 = j.2 from rfl]
    rw [ha, mul_one, ← mul_zero (25 : S)]
    apply lift_congr (m := 25) (u := 25) (by decide)
    simpa [rowMatrix, digit] using hr
  · intro l _ hne
    have hf : ¬(l.1.val+2=n+j.1.val ∧ l.2=j.2) := by
      rintro ⟨h₁,h₂⟩
      exact hne (Prod.ext (Fin.ext (by simp only [k]; omega)) h₂)
    simp [H,hf]

/-- Each equation concerns the independently defined five-adic blocks.
The witnesses enter the proof only through their packed entries. -/
def Verified.certificate (ht : 1 ≤ t) (lo : 2 ≤ length 1 t) (hi : length 1 t ≤ 250)
    (h : Verified t (6 * length 1 t) b y) : Cert 1 t where
  B := inverseMatrix _ b
  Y := rowMatrix _ y
  inverse := h.inverse_eq ht hi
  rows := h.rows_eq ht hi
  extra := h.extra_eq ht hi
  terminal := h.terminal_eq lo

end PaperLean.Five.System.Check
