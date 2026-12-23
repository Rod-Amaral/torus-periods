import TorusFiveArborSeedHits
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

open Torus.Pencil.Arbor Torus.Pencil.Arbor.Depth

namespace Digit

theorem merge (H:Feasible 3 (m+2) n z) (K:Prefix 3 (m+2) (t+1) z)
    (U:∀i:ZMod 3,¬marked m (ink 3 (m+1) (t+1) z) i)
    (D:∀i:ZMod 3,3^m≤b*(hits m t (child z i)).card):
    3^(m+1)≤b*(hits (m+1) (t+1) z).card:=by
  apply le_trans _ (Nat.mul_le_mul_left b (keep_all H K U))
  rw [mul_sum,show 3^(m+1)=∑_i:ZMod 3,3^m by simp [pow_succ',ZMod.card]]
  exact sum_le_sum fun i _=>D i

theorem count (H:Feasible 3 (m+1) n z) (K:Prefix 3 (m+1) t z)
    (E:Early m c z) (B:t+b=m+c):
    3^m≤3^(2*b+1)*(hits m t z).card ∧
    ∀A:ZMod 3,excludes m (ink 3 m t z) A → 3^m≤3^(2*b)*(hits m t z).card:=by
  induction m generalizing z t b with
  | zero=>
    have U:=one_hit H K
    rw [pow_zero]
    exact ⟨U.trans (Nat.le_mul_of_pos_left _ (by positivity)),
      fun _ _=>U.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩
  | succ m ih=>
    suffices D:3^(m+1)≤3^(2*b)*(hits (m+1) t z).card ∨
        (3^(m+1)≤3^(2*b+1)*(hits (m+1) t z).card ∧
        ∀A:ZMod 3,¬excludes (m+1) (ink 3 (m+1) t z) A) by
      rcases D with D|⟨D,V⟩
      · exact ⟨D.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))),fun _ _=>D⟩
      exact ⟨D,fun A U=>(V A U).elim⟩
    by_cases C:t≤c
    · exact .inl ((Nat.pow_le_pow_right (by decide:0<3) (by omega:m+1≤2*b)).trans
        (Nat.le_mul_of_pos_right _ (one_hit H K)))
    cases t with
    | zero=>omega
    | succ t=>
      have J (i:ZMod 3):Early m c (child z i):=down E H.lip K (by omega) i
      have P (i:ZMod 3):Feasible 3 (m+1) n (child z i):=
        (H.raise_height (Nat.le_succ n)).restrict i
      have Y (i:ZMod 3):=ih (P i) (K.down H.lip i) (J i) (show t+b=m+c by omega)
      by_cases W:∀i:ZMod 3,varied m (branch (ink 3 (m+1) (t+1) z) i)
      · by_cases T:∃i:ZMod 3,marked m (ink 3 (m+1) (t+1) z) i
        · obtain ⟨i,U⟩:=T
          obtain ⟨j,L⟩:=freeBranch W
          obtain ⟨_,_,_,_,V⟩:=U.line
          have Z:=V j (by rintro rfl;exact L U)
          rw [ink_eq] at Z
          right
          refine ⟨?_,fun _ R=>excludesMark W R U⟩
          rw [pow_succ',pow_succ' _ (2*b),mul_assoc]
          exact Nat.mul_le_mul_left _ (((Y j).2 _ Z).trans (Nat.mul_le_mul_left _ (keep_one H K L)))
        push Not at T
        by_cases U:∃A:ZMod 3,excludes (m+1) (ink 3 (m+1) (t+1) z) A
        · obtain ⟨A,R⟩:=U
          left
          apply merge H K T
          intro i
          apply (Y i).2 A
          rw [←ink_eq]
          exact fun _ X=>R _ (put_lt i X)
        push Not at U
        exact .inr ⟨merge H K T (fun i=>(Y i).1),U⟩
      push Not at W
      obtain ⟨i,V⟩:=W
      rw [ink_eq] at V
      have U:=longer (K.down H.lip i) V
      have D:=bound (J i) (P i).lip U
      have G:=(ih (P i) U (J i) (show t+1+(b-1)=m+c by omega)).1
      left
      rw [pow_succ',show 2*b=2*(b-1)+1+1 by omega,pow_succ' _ (2*(b-1)+1),mul_assoc]
      exact Nat.mul_le_mul_left _ (G.trans (Nat.mul_le_mul_left _ (keep_more H.lip i)))

end Digit

end Three

end Last

end Torus.Chain.Canopy
