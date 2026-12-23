import TorusFiveArborLastGuarantee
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

def Rich (k a:ℕ) (F:ℕ→ZMod 3→ZMod 3):Prop:=
  ∀u<3^a,∃x<3^k,Active (F (u+3^a*x))

theorem Rich.down (L:Rich k (a+1) F) (i:ZMod 3):Rich k a (branch F i):=by
  intro u U
  obtain ⟨x,X,V⟩:=L _ (put_lt i U)
  refine ⟨x,X,?_⟩
  rw [branch,put,show i.val+3*(u+3^a*x)=put i u+3^(a+1)*x by rw [put,pow_succ];ring]
  exact V

theorem Rich.live (L:Rich k a F):Last.live (k+a) F:=by
  obtain ⟨x,X,V⟩:=L 0 (by positivity)
  rw [zero_add] at V
  exact ⟨_,by rw [add_comm,pow_add];exact Nat.mul_lt_mul_of_pos_left X (by positivity),V⟩

noncomputable def catchRows (m:ℕ) (z:ℕ→ℤ) := (range (3^m)).filter (Good 3 m m z)

theorem one (H:Feasible 3 (m+1) n z) (K:Prefix 3 (m+1) m z):1≤(catchRows m z).card:=by
  obtain ⟨x,X,U⟩:=guaranteed H K
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,U⟩⟩

theorem carry (H:Feasible 3 (m+2) n z) (K:Prefix 3 (m+2) (m+1) z)
    (U:¬marked m (paint 3 (m+1) z) I) (X:x∈catchRows m (child z I)):
    put I x∈catchRows (m+1) z:=by
  obtain ⟨W,V⟩:=mem_filter.mp X
  have B:=mem_range.mp W
  refine mem_filter.mpr ⟨mem_range.mpr (put_lt I B),
    Good.step H (put_lt I B) K (by omega) ?_ (fun A=>U ⟨x,B,A⟩)⟩
  rw [Nat.add_sub_cancel]
  exact V.up H.lip

theorem carry_one (H:Feasible 3 (m+2) n z) (K:Prefix 3 (m+2) (m+1) z)
    (U:¬marked m (paint 3 (m+1) z) I):
    (catchRows m (child z I)).card≤(catchRows (m+1) z).card:=by
  apply card_le_card_of_injOn (put I) (fun _ X=>carry H K U X)
  intro x _ y _ E
  simpa only [put_div] using congrArg (fun u:ℕ=>u/3) E

theorem carry_all (H:Feasible 3 (m+2) n z) (K:Prefix 3 (m+2) (m+1) z)
    (U:∀i:ZMod 3,¬marked m (paint 3 (m+1) z) i):
    (∑i:ZMod 3,(catchRows m (child z i)).card)≤(catchRows (m+1) z).card:=by
  simp only [catchRows,card_filter]
  rw [sum_digits]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro x X
  split
  next v=>
    exact le_of_eq (ite_eq_left (mem_filter.mp
      (carry H K (U i) (mem_filter.mpr ⟨X,v⟩))).2).symm
  exact Nat.zero_le _

end Three

end Last

end Torus.Chain.Canopy
