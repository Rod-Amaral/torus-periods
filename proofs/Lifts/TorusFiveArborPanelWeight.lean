import TorusFiveArborChainShort
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

def entry (z:ℕ→ℤ) (i x:ZMod p) := z (put i x.val)

def pay (d:ℕ) (r:ZMod p) (z:ℕ→ℤ) (i x j y:ZMod p) :=
  wt 2 d r ((put j y.val:ℤ)-put i x.val) (entry z j y-entry z i x)

def cost (d:ℕ) (r:ZMod p) (z:ℕ→ℤ) (i x j:ZMod p) := ∑ y, pay d r z i x j y

theorem small (i x:ZMod p) : put i x.val < p^2 :=
  put_lt i (by rw [pow_one];exact ZMod.val_lt x)

theorem bound (H:Feasible p 2 n z) (R:r≠0) (d:ℕ) (i x:ZMod p) :
    ∑ j,cost d r z i x j ≤ p := by
  have B:=load_any (d:=d) H.free (small i x) R
  rw [load,sum_digits] at B
  simp only [sum_digits p 0,pow_zero,sum_range_one,put_zero] at B
  rw [pow_one] at B
  exact B

theorem two (H:Feasible p 2 n z) (R:r≠0) (d:ℕ) (i x:ZMod p) (J:j≠k) :
    cost d r z i x j + cost d r z i x k ≤ p := by
  have E:=sum_le_sum_of_subset (f:=cost d r z i x)
    (subset_univ ({j,k}:Finset (ZMod p)))
  rw [sum_pair J] at E
  exact E.trans (bound H R d i x)

theorem within (H:Feasible p 2 n z) (R:r≠0) (d:ℕ) (i x:ZMod p) (J:y≠w) :
    pay d r z i x i y + pay d r z i x i w ≤ p := by
  have E:=sum_le_sum_of_subset (f:=pay d r z i x i)
    (subset_univ ({y,w}:Finset (ZMod p)))
  rw [sum_pair J] at E
  exact E.trans ((single_le_sum (f:=cost d r z i x) (fun _ _=>Nat.zero_le _)
    (mem_univ i)).trans (bound H R d i x))

end Torus.Chain.Panel
