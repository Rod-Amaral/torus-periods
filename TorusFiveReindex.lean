import TorusFiveAlternatives

/-! Affine reindexing keeps track of the carry on all five inputs. -/
namespace Torus.Five.Balanced
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def change (a b i : K) := a+b*i
def correction (a b i : K) := (rep (change a b i)-rep a-rep b*rep i)/5
def mid (i j : K) := (i+j)*3
def delta (i j : K) := (rep i + rep j-2*rep (mid i j))/5

theorem corr (a b i : K) :
    5*correction a b i = rep (change a b i)-rep a-rep b*rep i := by
  apply Int.mul_ediv_cancel'
  apply five_dvd
  simp only [Int.cast_sub,Int.cast_mul,cast_rep,change]
  ring

theorem twice (i j : K) : 2*mid i j = i+j := by
  have q : (5:K) = 0 := by decide
  unfold mid
  linear_combination (i+j)*q

theorem dc (i j : K) : 5*delta i j = rep i + rep j-2*rep (mid i j) := by
  apply Int.mul_ediv_cancel'
  apply five_dvd
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,cast_rep,twice,sub_self]

theorem mid_map (a b i j : K) :
    mid (change a b i) (change a b j) = change a b (mid i j) := by
  apply mul_left_cancel₀ (by decide : (2:K) ≠ 0)
  rw [twice]
  unfold change
  linear_combination -b * twice i j

theorem delta_map (a b i j : K) :
    delta (change a b i) (change a b j) = correction a b i + correction a b j -
      2 * correction a b (mid i j) + rep b * delta i j := by
  apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
  rw [dc,mid_map]
  linear_combination -(corr a b i) - corr a b j + 2*corr a b (mid i j) - rep b * dc i j

namespace Model
variable (M : Model)

def perm (a b : K) : Model where
  X i := M.X (change a b i) + (correction a b i:K)*M.L
  U i := b*M.U (change a b i)
  V i := b*M.V (change a b i)
  E i := b*M.E (change a b i)
  L := b*M.L

def mul (c : K) : Model where
  X i := c*M.X i
  U i := c*M.U i
  V i := c*M.V i
  E i := c*M.E i
  L := c*M.L

theorem formula (i j : K) :
    M.R i j = M.X i+M.X j-2*M.X (mid i j) + (delta i j:K)*M.L -
      (j-i)*3*(M.U i+M.V j-2*M.E (mid i j)) := rfl

theorem R_perm (a b i j : K) :
    (M.perm a b).R i j = M.R (change a b i) (change a b j) := by
  rw [formula,formula,delta_map,mid_map]
  simp only [perm,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,cast_rep]
  unfold change
  ring

theorem R_mul (c i j : K) : (M.mul c).R i j = c*M.R i j := by
  rw [formula,formula]
  simp only [mul]
  ring

#print axioms R_perm
end Model
end Torus.Five.Balanced
