module

public import PaperLean.CuspCoordinates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descent on the cusp tree

Join two primitive points when their determinant is a unit. The
odd first coordinate makes the nearer neighbour unique. A centred
Bézout solution gives a nearer neighbour at every non-root cusp.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

namespace CuspTree

namespace Point

variable {u v w : Point}

def Neighbour (u v : Point) : Prop := u.area v = 1 ∨ u.area v = -1

theorem reverse (u v : Point) : v.area u = -u.area v := by unfold area; ring

theorem Neighbour.symm (h : Neighbour u v) : Neighbour v u := by
  unfold Neighbour at *
  rw [reverse]
  omega

theorem colour (u v : Point) : u.area v % 2 = (v.y-u.y)%2 := by
  rw [area, Int.sub_emod, Int.mul_emod, Int.mul_emod u.y v.x, u.odd,v.odd]
  omega

theorem Neighbour.diff (h : Neighbour u v) : u.y%2 ≠ v.y%2 := by
  have he := colour u v
  unfold Neighbour at h
  omega

theorem identity (u v : Point) : u.size * v.size = (u.dot v)^2 + (u.area v)^2 := by
  unfold size dot area
  ring

theorem Neighbour.formula (h : Neighbour u v) :
    u.size * v.size = (u.dot v)^2 + 1 := by
  rw [identity]
  rcases h with he|he <;> rw [he] <;> norm_num

theorem Neighbour.bound (h : Neighbour u v) (hs : v.size ≤ u.size) :
    -u.size < u.dot v ∧ u.dot v < u.size := by
  have ht := mul_le_mul_of_nonneg_left hs u.pos.le
  have he := h.formula
  constructor <;> by_contra! hh <;> nlinarith [u.pos]

private theorem descend {s t z : ℤ} (hs : 1 < s) (he : s*t = z^2+1)
    (hz : -s < z ∧ z < s) : t < s := by
  have hl : 0 ≤ s-1-z := by omega
  have hr : 0 ≤ s-1+z := by omega
  by_contra! hn
  nlinarith only [hs,he,mul_nonneg hl hr,mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ s)]

theorem Neighbour.distinct (h : Neighbour u v) : v.size ≠ u.size := by
  intro he
  by_cases hs : 1 < u.size
  · exact (descend hs h.formula (h.bound he.le)).ne he
  have hc : u.cusp = v.cusp := (u.size_le_one (by omega)).trans (v.size_le_one (by omega)).symm
  rw [eq_iff] at hc
  unfold Neighbour at h
  omega

theorem lower_unique (hv : Neighbour u v) (hw : Neighbour u w)
    (h₁ : v.size < u.size) (h₂ : w.size < u.size) : v.cusp = w.cusp := by
  have he : u.size * v.area w = u.dot v * u.area w - u.area v * u.dot w := by
    unfold size dot area
    ring
  have h₃ := hv.bound h₁.le
  have h₄ := hw.bound h₂.le
  have h₅ := hv.diff
  have h₆ := hw.diff
  have h₇ := colour v w
  have hb : -(2*u.size) < u.size*v.area w ∧ u.size*v.area w < 2*u.size := by
    rw [he]
    rcases hv with hv|hv <;> rcases hw with hw|hw <;>
      rw [hv,hw] <;> constructor <;> linarith
  rw [eq_iff]
  rcases (by omega : v.area w ≤ -2 ∨ v.area w = 0 ∨ 2 ≤ v.area w) with h|h|h
  · linarith [mul_le_mul_of_nonneg_left h u.pos.le]
  · exact h
  · linarith [mul_le_mul_of_nonneg_left h u.pos.le]

private theorem centre (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ b-2*k*a ∧ b-2*k*a < a := by
  let k := (b+a)/(2*a)
  have h₁ := Int.emod_nonneg (b+a) (show 2*a ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos (b+a) (show 0 < 2*a by omega)
  have he : (b+a)%(2*a) = b+a-2*k*a := by dsimp [k]; rw [Int.emod_def]; ring
  exact ⟨k,by omega,by omega⟩

theorem lower (u : Point) (h : u.cusp ≠ infinity) :
    ∃ v : Point, u.area v = 1 ∧ v.size < u.size := by
  have hs : 1 < u.size := lt_of_not_ge (fun ht => h (u.size_le_one ht))
  obtain ⟨a,b,hab⟩ := u.prim
  let x := (b+1)*u.x - b
  let y := (b+1)*u.y + a
  obtain ⟨k,hk⟩ := centre u.size (u.x*x+u.y*y) u.pos
  let c := x - 2*k*u.x
  let d := y - 2*k*u.y
  have he : u.x*d-u.y*c = 1 := by dsimp [c,d,x,y]; linear_combination hab
  have ho : x%2 = 1 := by
    unfold x
    rw [Int.sub_emod,Int.mul_emod,u.odd]
    omega
  have hc : c%2 = 1 := by
    unfold c
    rw [mul_assoc]
    omega
  let v : Point := ⟨c,d,hc,⟨-u.y,u.x,by linear_combination he⟩⟩
  have hv : Neighbour u v := Or.inl he
  have hj : u.dot v = u.x*x+u.y*y-2*k*u.size := by
    dsimp [dot,v,c,d,size]
    ring
  have hh : u.dot v ≠ -u.size := by
    intro hf
    have hg : IsUnit u.size := by
      apply isUnit_of_dvd_one
      refine ⟨v.size-u.size,?_⟩
      have hi := hv.formula
      rw [hf] at hi
      linear_combination -hi
    rw [Int.isUnit_iff] at hg
    omega
  exact ⟨v,he,descend hs hv.formula (by omega)⟩

end Point

end CuspTree

end PaperLean.Symbols
