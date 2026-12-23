import TorusFiveArborLastCarry
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

theorem full_branch (H:Feasible 3 (k+a+1) n z) (K:Prefix 3 (k+a+1) (k+a) z)
    (U:excludes (k+a) (paint 3 (k+a) z) A)
    (L:Rich k a (paint 3 (k+a) z)):
    3^a≤(catchRows (k+a) z).card:=by
  induction a generalizing z with
  | zero=>exact one H K
  | succ a ih=>
    have F (i:ZMod 3):Feasible 3 (k+a+1) n (child z i):=
      (H.raise_height (Nat.le_succ n)).restrict i
    have V (i:ZMod 3):Rich k a (paint 3 (k+a) (child z i)):=by
      rw [←branch_eq]
      exact L.down i
    have M (i:ZMod 3):live (k+a) (branch (paint 3 (k+a+1) z) i):=(L.down i).live
    have R (i:ZMod 3):excludes (k+a) (paint 3 (k+a) (child z i)) A:=by
      rw [←branch_eq]
      exact fun _ X=>U _ (put_lt i X)
    apply le_trans _ (carry_all H K (fun _ B=>reduce M U B))
    rw [show 3^(a+1)=∑_i:ZMod 3,3^a by simp [pow_succ',ZMod.card]]
    exact sum_le_sum (fun i _=>ih (F i) (K.down H.lip i) (R i) (V i))

theorem enough (H:Feasible 3 (k+a+1) n z) (K:Prefix 3 (k+a+1) (k+a) z)
    (L:Rich k a (paint 3 (k+a) z)):
    3^a≤3*(catchRows (k+a) z).card:=by
  induction a generalizing z with
  | zero=>rw [pow_zero];exact (one H K).trans (Nat.le_mul_of_pos_left _ (by decide))
  | succ a ih=>
    have F (i:ZMod 3):Feasible 3 (k+a+1) n (child z i):=
      (H.raise_height (Nat.le_succ n)).restrict i
    have V (i:ZMod 3):Rich k a (paint 3 (k+a) (child z i)):=by
      rw [←branch_eq]
      exact L.down i
    have M (i:ZMod 3):live (k+a) (branch (paint 3 (k+a+1) z) i):=(L.down i).live
    by_cases T:∃i:ZMod 3,marked (k+a) (paint 3 (k+a+1) z) i
    · obtain ⟨i,U⟩:=T
      obtain ⟨j,J⟩:=unmarked M
      obtain ⟨_,_,_,_,Y⟩:=U.line
      have Z:=Y j (by rintro rfl;exact J U)
      rw [branch_eq] at Z
      have P:=full_branch (F j) (K.down H.lip j) Z (V j)
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (P.trans (carry_one H K J))
    push Not at T
    apply le_trans _ (Nat.mul_le_mul_left _ (carry_all H K T))
    rw [mul_sum,show 3^(a+1)=∑_i:ZMod 3,3^a by simp [pow_succ',ZMod.card]]
    exact sum_le_sum fun i _=>ih (F i) (K.down H.lip i) (V i)

end Three

end Last

end Torus.Chain.Canopy
