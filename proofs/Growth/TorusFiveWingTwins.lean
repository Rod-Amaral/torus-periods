import TorusFiveWingOppose
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem zero_tag (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ):
    tag z h i p d 0=hits z h i p (d+1):=by simp [tag,augment]

theorem zero_strip (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ):
    strip z h p d 0=bulk z h p (d+1):=by simp [strip,augment]

theorem zero_far (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ):
    farther z h p d 0=bulk z (h+1) p (d+1)+bulk z (h-1) p (d+1):=by
  simp [farther,zero_strip]

theorem sum_two (z:ℕ→ℤ) (h:K) (p:ℤ):
    strip z h p 2 0+strip z h p 2 1+strip z h p 2 2=bulk z h p 2:=by
  have E:(∑u:K,strip z h p 2 u)=bulk z h p 2:=by
    unfold strip bulk
    rw [sum_comm]
    exact sum_congr rfl fun i _=>census z h i p 0
  rwa [sum3 _ 0,zero_add,show (0:K)-1=2 by decide] at E

theorem far_sum (z:ℕ→ℤ) (h:K) (p:ℤ):
    farther z h p 2 0+farther z h p 2 1+farther z h p 2 2=
    bulk z (h+1) p 2+bulk z (h-1) p 2:=by
  rw [←sum_two,←sum_two]
  simp only [farther,neg_zero,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
  omega

theorem missing (H:hits z h i p (d+2)=0) (u:K):tag z h i p (d+2) u=0:=by
  have P:=census z h i p d
  rw [sum3 _ u] at P
  omega

theorem twins (cap:FitsSlots 3 4 4 z) (P:hits z h i p 3=9)
    (Q:hits z h (i+1) p 3=9) (R:hits z h (i-1) p 3=0)
    (B:blocks (arr z h i p 1)) (C:blocks (arr z h (i+1) p 1))
    (W:bulk z (h+1) p 2+bulk z (h-1) p 2=54):
    farther z h p 2 1≤9 ∧ farther z h p 2 2≤9 ∧
    ∃u:K,tag z h i p 3 u=9 ∧ tag z h (i+1) p 3 u=9:=by
  have D:=listed cap (by decide:1≤4) B P
  have E:=listed cap (by decide:1≤4) C Q
  have T:=far_sum z h p
  have S:farther z h p 2 0=54-farther z h p 2 1-farther z h p 2 2:=by omega
  have U (r:K):tag z h (i-1) p 3 r=0:=missing (d:=1) R r
  have A:opposite (tag z h i p 3) (tag z h (i+1) p 3) (farther z h p 2 1)
      (farther z h p 2 2):=by
    intro u
    have M:=at_two cap B (.inl P) u
    have N:=at_two cap C (.inl Q) u
    simp only [beam,counts,add_zero,sub_zero,(by decide:∀i:K,i+1+1=i-1) i,add_sub_cancel_right,
      (by decide:∀u:K,u+2=u-1) u,(by decide:∀u:K,u-2=u+1) u,S,U,zero_add] at M N
    exact ⟨M,N⟩
  have L:farther z h p 2 1≤27 ∧ farther z h p 2 2≤27:=by
    obtain ⟨a,b,G⟩:=D
    have J:0<tag z h i p 3 a:=by rw [G,duo,ite_eq_left rfl];omega
    have K':=(A a).1 J
    omega
  exact oppose D E L.1 L.2 A

#print axioms twins

end Torus.Pencil.Fuse.Wing
