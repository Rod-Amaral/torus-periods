import TorusFiveArborTrineLength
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

theorem Node.stable_bill (S:Node a t D c n z f)
    (N:A≠B) (U:Absent (a+t+2) t D z f A) (P:PartialPrefix 3 (a+t+2) D z f B)
    (G:Dense (a+t+2) f B) (R:Rich (a+t+2) (100^j*q) f) (V:high (a+t+2) t D z≤q):
    Bill a t D (a+c) j z f B:=by
  induction j generalizing t n z f with
  | zero=>exact initial_bill S.proof.good.lip (S.stable (rich_now R V) N U)
  | succ j ih=>
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (S.start (rich_now R V)).ne'
    have h:=S.proof.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have W:=S.child_rich R V
    have H (i:F):high (a+t+2) t D (child z i)≤q:=(high_le S.proof.good.lip i).trans V
    obtain ⟨i,I⟩:=G.next
    have L:i+1≠i:=by simp
    have M:=(S.down W (i+1)).stable (rich_now (W _) (H _)) N (U.down S.proof.good.lip _)
    have Q:=S.carry P L M
    have E:=ih (S.down W i) (U.down S.proof.good.lip i) Q I (W i) (H i)
    exact E.ascend S.proof.good.lip P I

def cost (c:ℕ):ℕ:=100^(6*c+13)

theorem cost_ge (c:ℕ):100≤cost c:=by
  exact le_trans (le_of_eq (pow_one 100).symm)
    (Nat.pow_le_pow_right (by decide) (by omega:1≤6*c+13))

theorem Node.stable_sparse (S:Node a t D c n z f)
    (N:A≠B) (U:Absent (a+t+2) t D z f A) (P:PartialPrefix 3 (a+t+2) D z f B)
    (R:Rich (a+t+2) (cost c*high (a+t+2) t D z) f):
    6*groupSize 3 (a+t+2) f B<3^(a+t+2):=by
  by_contra! L
  have K:=S.limit (S.stable_bill (j:=6*c+13) N U P L R le_rfl)
  omega
end Torus.Pencil.Arbor.Depth.Trine
