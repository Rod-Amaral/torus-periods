import TorusFiveArborLastThree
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

noncomputable def fee (m:ℕ) (F:ℕ→ZMod 3→ZMod 3) (x:ℕ):ℕ:=
  (if ¬Blocked m F x then 1 else 0)+(if ¬Active (F x) then 3 else 0)

noncomputable def mass (m:ℕ) (F:ℕ→ZMod 3→ZMod 3):ℕ:=∑x∈range (3^m),fee m F x

noncomputable def localMass (m:ℕ) (F:ℕ→ZMod 3→ZMod 3) (i:ZMod 3):ℕ:=
  ∑x∈range (3^m),fee (m+1) F (put i x)

theorem split (m:ℕ) (F:ℕ→ZMod 3→ZMod 3):
    mass (m+1) F=∑i:ZMod 3,localMass m F i:=sum_digits 3 m _

theorem part_le (m:ℕ) (F:ℕ→ZMod 3→ZMod 3) (i:ZMod 3):
    localMass m F i≤mass (m+1) F:=by
  rw [split]
  exact single_le_sum (f:=localMass m F) (fun _ _=>Nat.zero_le _) (mem_univ i)

theorem inherit_le (D:¬marked m F I):mass m (branch F I)≤localMass m F I:=by
  apply sum_le_sum
  intro x X
  have K:=inside (mem_range.mp X) D
  unfold fee
  apply Nat.add_le_add_right
  split_ifs <;>first|omega|tauto

theorem inactive (D:¬live m (branch F I)):3^(m+1)≤mass (m+1) F:=by
  apply le_trans _ (part_le m F I)
  have E:3^(m+1)=∑_x∈range (3^m),(3:ℕ):=by simp [pow_succ]
  rw [E]
  apply sum_le_sum
  intro x X
  have N:¬Active (F (put I x)):=fun A=>D ⟨x,mem_range.mp X,A⟩
  unfold fee
  rw [ite_eq_left N]
  exact Nat.le_add_left _ _

theorem base (F:ℕ→ZMod 3→ZMod 3):3^0≤mass 0 F:=by
  simp [mass,fee,Blocked]

theorem excluded (U:excludes m F A):3^m≤mass m F:=by
  induction m generalizing F with
  | zero=>exact base _
  | succ m ih=>
    by_cases Q:∀i:ZMod 3,live m (branch F i)
    · rw [split]
      have T:3^(m+1)=∑_i:ZMod 3,3^m:=by simp [pow_succ',ZMod.card]
      rw [T]
      apply sum_le_sum
      intro i _
      have V:excludes m (branch F i) A:=fun x X=>U _ (put_lt i X)
      exact (ih V).trans (inherit_le (fun D=>reduce Q U D))
    push Not at Q
    obtain ⟨i,D⟩:=Q
    exact inactive D

end Three

end Last

end Torus.Chain.Canopy
