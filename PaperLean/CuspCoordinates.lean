module

public import PaperLean.SymbolSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive coordinates on the even-denominator cusps

A vertex (x,y) denotes the cusp x/(2y), where x is odd and
(x,y) is primitive. Vertices are unique up to simultaneous sign.
The squared Euclidean norm therefore descends to a positive
integer on the cusp set.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

namespace CuspTree


theorem odd_iff (x : ℤ) : (x : ZMod 2) = 1 ↔ x%2 = 1 := by
  rw [← sub_eq_zero, ← Int.cast_one (R := ZMod 2), ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

structure Point where
  x : ℤ
  y : ℤ
  odd : x%2 = 1
  prim : IsCoprime x y

namespace Point

def cusp (u : Point) : Cusp :=
  Quotient.mk projective ⟨u.x,2*u.y,(odd_iff u.x).mpr u.odd,by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨u.y,rfl⟩⟩

def area (u v : Point) := u.x*v.y - u.y*v.x

def dot (u v : Point) := u.x*v.x + u.y*v.y

def size (u : Point) := dot u u

theorem nz (u : Point) : u.x ≠ 0 := by have := u.odd; omega

theorem pos (u : Point) : 0 < u.size := by
  unfold size dot
  nlinarith [sq_pos_of_ne_zero u.nz, sq_nonneg u.y]

theorem eq_iff (u v : Point) : u.cusp = v.cusp ↔ area u v = 0 := by
  have he : u.cusp = v.cusp ↔ u.x*(2*v.y) = 2*u.y*v.x :=
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  rw [he]
  unfold area
  constructor <;> intro h <;> linarith

theorem signs {u v : Point} (he : u.cusp = v.cusp) :
    (u.x=v.x ∧ u.y=v.y) ∨ (u.x= -v.x ∧ u.y= -v.y) := by
  rw [eq_iff,area] at he
  obtain ⟨a,b,h⟩ := v.prim
  let t := a*u.x + b*u.y
  have hx : u.x = t*v.x := by
    dsimp [t]
    linear_combination -u.x*h + b*he
  have hy : u.y = t*v.y := by
    dsimp [t]
    linear_combination -u.y*h - a*he
  obtain ⟨c,d,h'⟩ := u.prim
  have hu : IsUnit t := by
    apply isUnit_of_dvd_one
    refine ⟨c*v.x+d*v.y,?_⟩
    rw [hx,hy] at h'
    linear_combination -h'
  rw [Int.isUnit_iff] at hu
  rcases (by omega : t=1 ∨ t= -1) with ht|ht
  · left; simpa [ht] using And.intro hx hy
  · right; simpa [ht] using And.intro hx hy

theorem surj : Function.Surjective cusp := by
  intro z
  induction z using Quotient.inductionOn with
  | _ v =>
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v.y 2).mp v.bottom
    norm_num at hb
    let g : ℤ := Int.gcd v.x b
    obtain ⟨x,hx⟩ := Int.gcd_dvd_left v.x b
    obtain ⟨y,hy⟩ := Int.gcd_dvd_right v.x b
    change v.x = g*x at hx
    change b = g*y at hy
    have hg : g ≠ 0 := by intro he; exact v.ne_zero (by rw [hx,he,zero_mul])
    have hodd : x%2 = 1 := by
      by_contra! h
      obtain ⟨k,hk⟩ : (2 : ℤ) ∣ x := by omega
      have hh := (odd_iff _).mp v.top
      have hv : v.x = 2*(g*k) := by rw [hx,hk]; ring
      omega
    have hc : IsCoprime x y := by
      refine ⟨Int.gcdA v.x b,Int.gcdB v.x b,?_⟩
      apply mul_left_cancel₀ hg
      have he : g = v.x*Int.gcdA v.x b + b*Int.gcdB v.x b := Int.gcd_eq_gcd_ab _ _
      linear_combination -he - (Int.gcdA v.x b)*hx - (Int.gcdB v.x b)*hy
    refine ⟨⟨x,y,hodd,hc⟩,Quotient.sound ?_⟩
    change x*v.y = 2*y*v.x
    rw [hb,hx,hy]
    ring

def origin : Point := ⟨1,0,by decide,⟨1,0,by decide⟩⟩

theorem cusp_origin : origin.cusp = infinity := by
  apply Quotient.sound
  change (1 : ℤ)*0 = 2*0*1
  decide

theorem size_le_one (u : Point) (h : u.size ≤ 1) : u.cusp = infinity := by
  have hy : u.y = 0 := by
    unfold size dot at h
    by_contra hy
    nlinarith [sq_pos_of_ne_zero u.nz, sq_pos_of_ne_zero hy]
  rw [← cusp_origin,eq_iff]
  simp [area,origin,hy]

end Point

def size (c : Cusp) := (Point.surj c).choose.size

@[simp] theorem size_cusp (u : Point) : size u.cusp = u.size := by
  unfold size Point.size Point.dot
  rcases Point.signs (Point.surj u.cusp).choose_spec with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;>
    rw [hx,hy]; ring

@[simp] theorem size_infty : size infinity = 1 := by
  rw [← Point.cusp_origin,size_cusp]
  decide

end CuspTree

end PaperLean.Symbols
