module

public import PaperLean.CuspDescent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The edge orbit at level four

The two endpoints of the basic edge are infinity and 1/2.
For a sign-normalized matrix g, the first endpoint has even y
and the second has odd y. These colours distinguish the ends of
an unoriented edge. Each edge occurs for exactly one g.
-/

@[expose] public section
noncomputable section
namespace PaperLean.Symbols

open Matrix Finset LocalMatrix

namespace CuspTree


namespace Point

def opposite (u : Point) : Point := ⟨-u.x,-u.y,by have := u.odd; omega,by
  obtain ⟨a,b,h⟩ := u.prim
  exact ⟨-a,-b,by linear_combination h⟩⟩

theorem cusp_opposite (u : Point) : u.opposite.cusp = u.cusp := by
  rw [eq_iff]
  dsimp [opposite,area]
  ring

theorem same_colour {u v : Point} (he : u.cusp = v.cusp) : u.y%2 = v.y%2 := by
  rcases signs he with ⟨_,h⟩|⟨_,h⟩ <;> omega

end Point

variable (g : Level 4)

def y₀ := g.mat 1 0 / 2

theorem twice_y : 2*y₀ g = g.mat 1 0 := by
  have h := g.lower
  norm_num at h
  unfold y₀
  omega

theorem y_even : y₀ g % 2 = 0 := by
  have h := g.lower
  norm_num at h
  unfold y₀
  omega

theorem top_mod : g.mat 0 0 % 4 = 1 := by
  have h := g.four.top
  norm_num at h
  omega

theorem det_pair :
    g.mat 0 0 * (y₀ g + g.mat 1 1) - y₀ g*(g.mat 0 0 + 2*g.mat 0 1) = 1 := by
  have hd := g.det
  rw [det_fin_two] at hd
  linear_combination hd - (g.mat 0 1)*(twice_y g)

def start : Point where
  x := g.mat 0 0
  y := y₀ g
  odd := by have := top_mod g; omega
  prim := ⟨y₀ g + g.mat 1 1, -(g.mat 0 0 + 2*g.mat 0 1),by linear_combination det_pair g⟩

def finish : Point where
  x := g.mat 0 0 + 2*g.mat 0 1
  y := y₀ g + g.mat 1 1
  odd := by have := top_mod g; omega
  prim := ⟨-y₀ g,g.mat 0 0,by linear_combination det_pair g⟩

theorem unit_area : (start g).area (finish g) = 1 := det_pair g

theorem adjacent : (start g).Neighbour (finish g) := Or.inl (unit_area g)

theorem colour_diff (k : Level 4) : (start g).cusp ≠ (finish k).cusp := by
  intro he
  have h := Point.same_colour he
  exact (adjacent k).diff (((y_even k).trans (y_even g).symm).trans h)

theorem endpoints_injective {g k : Level 4}
    (hs : (start g).cusp = (start k).cusp) (hf : (finish g).cusp = (finish k).cusp) : g=k := by
  have hg := top_mod g
  have hk := top_mod k
  have he : (start g).x = (start k).x ∧ (start g).y = (start k).y := by
    rcases Point.signs hs with h|⟨hx,_⟩
    · exact h
    · dsimp [start] at hx
      omega
  have hr : (finish g).x = (finish k).x ∧ (finish g).y = (finish k).y := by
    rcases Point.signs hf with h | ⟨hx,hy⟩
    · exact h
    · have h₁ := unit_area g
      have h₂ := unit_area k
      rw [Point.area,he.1,he.2,hx,hy] at h₁
      unfold Point.area at h₂
      linarith
  dsimp [start,finish] at he hr
  have h₁ := twice_y g
  have h₂ := twice_y k
  apply Level.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;> omega

def join (u v : Point) : IntMat2 := !![u.x, (v.x-u.x)/2; 2*u.y, v.y-u.y]

theorem half (u v : Point) : 2*((v.x-u.x)/2) = v.x-u.x := by
  have := u.odd
  have := v.odd
  omega

theorem ordered (u v : Point) (ha : u.area v = 1) (hc : u.y%2 = 0) :
    ∃ g : Level 4, (start g).cusp = u.cusp ∧ (finish g).cusp = v.cusp := by
  have hd : (join u v).det = 1 := by
    rw [det_fin_two]
    dsimp [join]
    unfold Point.area at ha
    linear_combination ha - u.y * half u v
  have hl : ((4 : ℕ) : ℤ) ∣ (join u v) 1 0 := by dsimp [join]; omega
  obtain ⟨g,he⟩ := Level.exists_sign (dvd_refl 4) hd hl
  have hh := half u v
  have ht := twice_y g
  refine ⟨g,?_⟩
  rw [Point.eq_iff,Point.eq_iff]
  dsimp [Point.area,start,finish]
  rcases he with he|he
  · rw [← he] at ht ⊢
    dsimp [join] at ht ⊢
    rw [show y₀ g = u.y by omega,hh]
    constructor <;> ring
  · have hm : g.mat = -(join u v) := by rw [he,neg_neg]
    rw [hm] at ht ⊢
    simp only [Matrix.neg_apply] at ht ⊢
    dsimp [join] at ht ⊢
    rw [show y₀ g = -u.y by omega, mul_neg,hh]
    constructor <;> ring

theorem edge_exists (u v : Point) (ha : u.area v = 1) :
    ∃ g : Level 4, ((start g).cusp = u.cusp ∧ (finish g).cusp = v.cusp) ∨
      ((start g).cusp = v.cusp ∧ (finish g).cusp = u.cusp) := by
  by_cases hc : u.y%2 = 0
  · obtain ⟨g,he⟩ := ordered u v ha hc
    exact ⟨g,Or.inl he⟩
  have hd : u.y%2 ≠ v.y%2 := (show u.Neighbour v from Or.inl ha).diff
  have he : v.area u.opposite = 1 := by
    dsimp [Point.area,Point.opposite] at *
    linear_combination ha
  obtain ⟨g,hg,hk⟩ := ordered v u.opposite he (by omega)
  exact ⟨g,Or.inr ⟨hg,hk.trans u.cusp_opposite⟩⟩

end CuspTree

end PaperLean.Symbols
