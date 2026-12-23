import TorusFiveArborLastMass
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

theorem third (m:ℕ) (F:ℕ→ZMod 3→ZMod 3):3^m≤3*mass m F:=by
  induction m generalizing F with
  | zero=>have:=base F;omega
  | succ m ih=>
    by_cases Q:∀i:ZMod 3,live m (branch F i)
    · by_cases T:∃i:ZMod 3,marked m F i
      · obtain ⟨i,U⟩:=T
        obtain ⟨j,J⟩:=unmarked Q
        obtain ⟨a,r,_,_,V⟩:=U.line
        have Y:=excluded (V j (by rintro rfl;exact J U))
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ (Y.trans ((inherit_le J).trans (part_le _ _ _)))
      push Not at T
      rw [split,mul_sum]
      have E:3^(m+1)=∑_i:ZMod 3,3^m:=by simp [pow_succ',ZMod.card]
      rw [E]
      exact sum_le_sum fun i _=>(ih _).trans (Nat.mul_le_mul_left _ (inherit_le (T i)))
    push Not at Q
    obtain ⟨i,D⟩:=Q
    have:=inactive D
    omega

noncomputable def openRows (m:ℕ) (F:ℕ→ZMod 3→ZMod 3):Finset ℕ:=
  (range (3^m)).filter fun x=>¬Blocked m F x

noncomputable def still (m:ℕ) (F:ℕ→ZMod 3→ZMod 3):Finset ℕ:=
  (range (3^m)).filter fun x=>¬Active (F x)

theorem count (m:ℕ) (F:ℕ→ZMod 3→ZMod 3):
    3^m≤3*(openRows m F).card+9*(still m F).card:=by
  have E:mass m F=(openRows m F).card+3*(still m F).card:=by
    simp only [mass,fee,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,openRows,still,mul_one]
    rw [mul_comm _ 3]
  have Q:=third m F
  rw [E] at Q
  omega

theorem limits (H:Feasible 3 (m+1) (m+1+(c+m)+1) z)
    (K:Together 3 m z (range (3^(m+1)))) (V:3^m≤b*(openRows m (paint 3 m z)).card):
    3+(m+1)*2<4*b*3^(c+3):=by
  exact cost (by decide) H K (filter_subset _ _) (fun _ X=>(mem_filter.mp X).2) V

theorem exceptions (H:Feasible 3 (m+1) (m+1+(c+m)+1) z)
    (K:Together 3 m z (range (3^(m+1)))) (U:36*(still m (paint 3 m z)).card≤3^m):
    3+(m+1)*2<16*3^(c+3):=by
  apply limits (b:=4) H K
  have:=count m (paint 3 m z)
  omega

theorem varies (H:Feasible 3 (m+1) (m+1+(c+m)+1) z)
    (K:Together 3 m z (range (3^(m+1)))) (U:∀x<3^m,Active (paint 3 m z x)):
    3+(m+1)*2<12*3^(c+3):=by
  apply limits (b:=3) H K
  have N:still m (paint 3 m z)=∅:=by
    apply eq_empty_of_forall_notMem
    intro x X
    exact (mem_filter.mp X).2 (U x (mem_range.mp (mem_filter.mp X).1))
  have V:=count m (paint 3 m z)
  simpa only [N,card_empty,mul_zero,add_zero] using V

end Three

end Last

end Torus.Chain.Canopy
