import TorusFiveArborTrineStable
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

theorem enough (M:q<groupSize 3 m f B) (U:2*groupSize 3 m f B≤3^m):Rich m q f:=by
  intro C
  by_cases L:C=B
  · subst C
    have :=away_sum 3 m f B
    omega
  exact M.trans_le (minority_size L)

theorem low_threshold (R:Rich m (cost c*q) f):Rich m (100*q) f:=
  R.less (Nat.mul_le_mul_right q (cost_ge c))

theorem Node.stable_few (S:Node a t D c n z f)
    (N:A≠B) (U:Absent (a+t+2) t D z f A) (P:PartialPrefix 3 (a+t+2) D z f B)
    (R:Rich (a+t+2) (cost c*high (a+t+2) t D z) f):
    groupSize 3 (a+t+2) f B≤cost c*high (a+t+2) t D z:=by
  induction t generalizing n z f with
  | zero=>
    have H:=S.start ((low_threshold R).less (by omega))
    omega
  | succ t ih=>
    have h:=S.proof.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have W:=S.child_rich (j:=0) (low_threshold R) le_rfl
    have M:=S.stable_sparse N U P R
    rw [show a+(t+1)+2=a+t+3 by omega,pow_succ' 3 (a+t+2)] at M
    rw [show a+(t+1)+2=a+t+3 by omega,sizes,high_sum S.proof.good.lip,mul_sum]
    apply sum_le_sum
    intro i _
    by_contra! L
    have J:groupSize 3 (a+t+2) (f ∘ put i) B≤groupSize 3 (a+t+3) f B:=by
      rw [sizes (a+t+2) f B]
      exact single_le_sum (f:=fun i=>groupSize 3 (a+t+2) (f ∘ put i) B) (fun _ _=>Nat.zero_le _) (mem_univ i)
    have K:=enough L (by omega)
    have I:i+1≠i:=by simp
    have Z:=rich_now (W (i+1)) (high_le S.proof.good.lip (i+1))
    have Y:=(S.down W (i+1)).stable Z N (U.down S.proof.good.lip _)
    exact L.not_ge (ih (S.down W i) (U.down S.proof.good.lip i) (S.carry P I Y) K)
end Torus.Pencil.Arbor.Depth.Trine
