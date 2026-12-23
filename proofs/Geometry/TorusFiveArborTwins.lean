import TorusFiveArborBuffer
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

theorem Buffer.twins (R:Buffer z B C p x y) (P:hits z h i p 3=9)
    (Q:hits z h (i+1) p 3=9) (Z:hits z h (i-1) p 3=0)
    (U:blocks (arr z h i p 1)) (V:blocks (arr z h (i+1) p 1))
    (W:bulk z (h+1) p 2+bulk z (h-1) p 2=54):
    farther z h p 2 1+x≤9 ∧ farther z h p 2 2+y≤9 ∧
    ∃u:K,tag z h i p 3 u=9 ∧ tag z h (i+1) p 3 u=9:=by
  have g:1≤B:=by have:=R.start.high;omega
  have D:=choices R.start.site.state g U P
  have E:=choices R.start.site.state g V Q
  have T:=far_sum z h p
  have O (r:K):tag z h (i-1) p 3 r=0:=Wing.missing (d:=1) Z r
  have L:farther z h p 2 1+x≤27 ∧ farther z h p 2 2+y≤27:=by
    obtain ⟨a,b,G⟩:=D
    have J:0<tag z h i p 3 a:=by rw [G,duo,ite_eq_left rfl];omega
    have K':=R.test U (.inl P) a J
    rw [at_digit z h i p 2 a 1,at_digit z h i p 2 a 2] at K'
    omega
  have S (n:ℕ):farther z h p 2 0+n-x-y=
      54-(farther z h p 2 1+x)-(farther z h p 2 2+y)+n:=by omega
  have A:opposite (tag z h i p 3) (tag z h (i+1) p 3) (farther z h p 2 1+x)
      (farther z h p 2 2+y):=by
    intro u
    have M:=R.test U (.inl P) u
    have N:=R.test V (.inl Q) u
    simp only [at_digit z h i p 2 u,at_digit z h (i+1) p 2 u,S,
      show ∀n,farther z h p 2 1+n+x=farther z h p 2 1+x+n from fun _=>add_right_comm _ _ _,
      show ∀n,farther z h p 2 2+n+y=farther z h p 2 2+y+n from fun _=>add_right_comm _ _ _,
      beam,counts,add_zero,sub_zero,(by decide:∀i:K,i+1+1=i-1) i,add_sub_cancel_right,
      (by decide:∀u:K,u+2=u-1) u,(by decide:∀u:K,u-2=u+1) u,O,zero_add] at M N
    exact ⟨M,N⟩
  exact oppose D E L.1 L.2 A

theorem Buffer.together (R:Buffer z B C p x y) (H:Unpaired z h i p):
    farther z h p 2 1+x≤9 ∧ farther z h p 2 2+y≤9 ∧
    ∃u:K,tag z h i p 3 u=9 ∧ tag z h (i+1) p 3 u=9:=by
  have D:tag z h (i-1) p 2 0=0:=Wing.missing (d:=0) H.other _
  rw [zero_tag] at D
  obtain ⟨_,A,B,_⟩:=Group.trio h
  have P:=packed_bulk (H.away _ A.symm)
  have Q:=packed_bulk (H.away _ B.symm)
  have T:=H.special
  have F {j:K}:=blockChild (i:=j) (h:=h) (p:=p) R.start.site.state R.start.site.ok.lip
  refine R.twins H.matchA H.matchB D (F H.row ?_) (F H.mate ?_) (by omega)
  · rw [split_cost,split_cost]
    simp only [nearer,show -(1:K)=2 by decide,show -(2:K)=1 by decide,Nat.zero_add]
    omega
  rw [split_cost,split_cost]
  simp only [nearer,(by decide:∀i:K,i+1+1=i-1) i,Nat.zero_add]
  omega

#print axioms Buffer.together

end Torus.Pencil.Fuse.Arbor
