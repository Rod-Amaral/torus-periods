import TorusFiveArborTrineUnique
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

theorem Node.carry (S:Node a (t+1) D c (n+1) z f)
    (P:PartialPrefix 3 (a+t+3) D z f B) (L:l≠i)
    (W:Witness (a+t+2) t D (child z l) (f ∘ put l) B):
    PartialPrefix 3 (a+t+2) D (child z i) (f ∘ put i) B:=by
  obtain ⟨u,U,C,H⟩:=W
  have V (y) (Y:y<3^(a+t+2)) (K:f (put i y)=B):Related D z (put l u) (put i y):=by
    have G:=put_lt l U
    have J:=put_lt i Y
    apply must_match (t:=t+1) S.proof.good S.lim G J ((at_child S.proof.good.lip l).mpr H)
    · rw [Exact,pow_zero,pow_one]
      refine ⟨one_dvd _,?_⟩
      intro N
      have R:(put l u:F)=(put i y:F):=(ZMod.natCast_eq_natCast_iff _ _ 3).mpr
        (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr N))
      rw [put_cast,put_cast] at R
      exact L R
    exact P _ G C _ J K
  intro x X R y Y K
  have Z:=V x X R
  have T:=V y Y K
  unfold Related at Z T
  have F₁:=dvd_sub T Z
  rw [sub_sub_sub_cancel_right,dy S.proof.good.lip,pow_succ'] at F₁
  exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp F₁

theorem Node.stable (S:Node a t D c n z f)
    (R:Rich (a+t+2) (high (a+t+2) t D z) f)
    (N:A≠B) (U:Absent (a+t+2) t D z f A):
    Witness (a+t+2) t D z f B:=by
  by_contra V
  exact N (S.unique R U V)

theorem Node.child_rich (S:Node a (t+1) D c (n+1) z f)
    (R:Rich (a+t+3) (100^(j+1)*q) f) (V:high (a+t+3) (t+1) D z≤q)
    (i:F):Rich (a+t+2) (100^j*q) (f ∘ put i):=by
  apply S.transmit _ i
  apply R.less
  rw [pow_succ',mul_assoc]
  have H:q≤100^j*q:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  omega

theorem rich_now (R:Rich m (100^j*q) f) (V:high m t D z≤q):
    Rich m (high m t D z) f:=R.less (V.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))

end Torus.Pencil.Arbor.Depth.Trine
