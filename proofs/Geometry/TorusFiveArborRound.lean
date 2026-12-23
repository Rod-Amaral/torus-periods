import TorusFiveArborCost
import TorusFiveArborStill
import TorusFiveArborNineInfo
import TorusFiveArborPairInfo
import TorusFiveArborHeavyInfo
import TorusFiveArborHeavyTest
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {m n:ℕ}

structure Round (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) (q:ℤ) (h:K) (x n:ℕ) : Prop where
  plan : Plan z B C
  high : 3<B
  bill : paid z C q 3=162
  left : loss z C q 1=x
  right : loss z C q 2=x
  sum : farther z h q 3 0+farther z h q 3 1+farther z h q 3 2=54
  source : ∃R, Plays R (layout z C h q 2) ∧ (collection n≠[] → arrangementOf R∈collection n)

theorem Level.roundAt (H:Level z B C p) (g:3<B) (P:Main (design z p) u 1 1)
    (X:loss z C (augment p 2 u) 1=x) (Y:loss z C (augment p 2 u) 2=x) (h v:K)
    (E:Plate z C p u h v=n) :
    Round z B C (augment (augment p 2 u) 3 v) h x n:=by
  let s:=augment p 2 u
  let q:=augment s 3 v
  have K0:q≡s [ZMOD (3:ℤ)^3]:=(keep s 1 v).symm
  have L (r:K):loss z C q r=loss z C s r:=by unfold loss;rw [sameFund z C 3 r K0]
  refine ⟨H.site.state,g,(pay_same z C K0).trans (H.expense u),(L 1).trans X,(L 2).trans Y,?_,?_⟩
  · have size (i:K):bulk z i q 3=27:=by
      have W:=H.sizes i u
      rw [(ones P i).1] at W
      have D:bulk z i q 3=bulk z i s 3:=sum_congr rfl fun _ _=>hits_eq _ _ _ _ K0
      exact D.trans W
    rw [total3,size,size]
  obtain ⟨D,G,J⟩:=ones P h
  have U:=H.withinAt h u
  have T:=H.play h u v
  dsimp only at T U
  unfold Plate at E
  rw [G,J] at T U E
  have W:=lookup7 (H.rows h u) U D v
  unfold congruentAt at W
  rw [E] at W
  exact ⟨_,T,W⟩

theorem Round.four (R:Round z B C q h x n): paid z C q 4+2*x=216:=by
  have L:=loss_eq z C q 1
  have J:=loss_eq z C q 2
  rw [R.left] at L
  rw [R.right] at J
  rw [pay_next z C q 3,R.bill]
  omega

theorem Round.cost (R:Round z B C q h x n):
    farther z h q 3 1+3*avail z C h q 3 1≤27-x ∨ 27<farther z h q 3 1+x:=by
  have L:=loss_eq z C q 1
  rw [R.left] at L
  unfold avail
  omega

#print axioms Level.roundAt
#print axioms Round.four

end Torus.Pencil.Fuse.Arbor
