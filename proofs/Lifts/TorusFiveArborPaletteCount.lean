import TorusFiveArborPalette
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

noncomputable def feeAt (k a:ℕ) (z:ℕ→ℤ):ℕ:=
  (catchRows (k+a) z).card+3*(flat k a (paint 3 (k+a) z)).card

theorem feeAt_step (k a:ℕ) (z:ℕ→ℤ) (i:ZMod 3)
    (H:Feasible 3 (k+a+2) n z) (K:Prefix 3 (k+a+2) (k+a+1) z)
    (L:¬marked (k+a) (paint 3 (k+a+1) z) i):feeAt k a (child z i)≤feeAt k (a+1) z:=by
  unfold feeAt
  rw [←branch_eq]
  exact Nat.add_le_add (carry_one H K L) (Nat.mul_le_mul_left _ (flat_le _ _ _ _))

theorem feeAt_all (k a:ℕ) (z:ℕ→ℤ)
    (H:Feasible 3 (k+a+2) n z) (K:Prefix 3 (k+a+2) (k+a+1) z)
    (L:∀i:ZMod 3,¬marked (k+a) (paint 3 (k+a+1) z) i):
    (∑i:ZMod 3,feeAt k a (child z i))≤feeAt k (a+1) z:=by
  unfold feeAt
  rw [sum_add_distrib,←mul_sum,flat_sum]
  simp only [show k+(a+1)=k+a+1 by omega,branch_eq]
  exact Nat.add_le_add_right (carry_all H K L) _

theorem feeAt_flat (Q:¬varied (k+a) (branch (paint 3 (k+a+1) z) I)):
    3^(a+1)≤feeAt k (a+1) z:=by
  unfold feeAt
  have B:=flat_le k a (paint 3 (k+a+1) z) I
  rw [flat_full Q] at B
  rw [pow_succ']
  exact (Nat.mul_le_mul_left _ B).trans (Nat.le_add_left _ _)

theorem feeAt_two (H:Feasible 3 (k+a+1) n z) (K:Prefix 3 (k+a+1) (k+a) z)
    (U:excludes (k+a) (paint 3 (k+a) z) A):
    3^a≤feeAt k a z:=by
  induction a generalizing z with
  | zero=>exact (one H K).trans (Nat.le_add_right _ _)
  | succ a ih=>
    by_cases M:∀i:ZMod 3,varied (k+a) (branch (paint 3 (k+a+1) z) i)
    · have R (i:ZMod 3):excludes (k+a) (paint 3 (k+a) (child z i)) A:=by
        rw [←branch_eq]
        exact fun _ X=>U _ (put_lt i X)
      apply le_trans _ (feeAt_all k a z H K (fun _ B=>excludesMark M U B))
      rw [show 3^(a+1)=∑_i:ZMod 3,3^a by simp [pow_succ',ZMod.card]]
      exact sum_le_sum (fun i _=>ih ((H.raise_height (Nat.le_succ n)).restrict i)
        (K.down H.lip i) (R i))
    push Not at M
    obtain ⟨i,D⟩:=M
    exact feeAt_flat D

theorem feeAt_general (H:Feasible 3 (k+a+1) n z) (K:Prefix 3 (k+a+1) (k+a) z):
    3^a≤3*feeAt k a z:=by
  induction a generalizing z with
  | zero=>rw [pow_zero];exact (one H K).trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  | succ a ih=>
    have F (i:ZMod 3):Feasible 3 (k+a+1) n (child z i):=
      (H.raise_height (Nat.le_succ n)).restrict i
    by_cases M:∀i:ZMod 3,varied (k+a) (branch (paint 3 (k+a+1) z) i)
    · by_cases T:∃i:ZMod 3,marked (k+a) (paint 3 (k+a+1) z) i
      · obtain ⟨i,U⟩:=T
        obtain ⟨j,J⟩:=freeBranch M
        obtain ⟨_,_,_,_,Y⟩:=U.line
        have Z:=Y j (by rintro rfl;exact J U)
        rw [branch_eq] at Z
        have P:=feeAt_two (k:=k) (a:=a) (F j) (K.down H.lip j) Z
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ (P.trans (feeAt_step k a z j H K J))
      push Not at T
      apply le_trans _ (Nat.mul_le_mul_left _ (feeAt_all k a z H K T))
      rw [mul_sum,show 3^(a+1)=∑_i:ZMod 3,3^a by simp [pow_succ',ZMod.card]]
      exact sum_le_sum fun i _=>ih (F i) (K.down H.lip i)
    push Not at M
    obtain ⟨i,D⟩:=M
    exact (feeAt_flat D).trans (Nat.le_mul_of_pos_left _ (by decide))

end Three

end Last

end Torus.Chain.Canopy
