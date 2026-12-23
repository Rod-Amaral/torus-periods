import TorusFiveArborRows
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def included (M:Map') := ∃i u:K,0<points (M i u)
instance (M:Map'):Decidable (included M):=by unfold included;infer_instance

theorem atEntry (cap:Plan z B C) (g:d+1≤B) (h i:K) (p:ℤ) (u:K)
    (V:0<points (layout z C h p d i u)) :
    farther z h p (d+1) 1+3*avail z C h p (d+1) 1≤fund z C p (d+1) 1 ∧
    farther z h p (d+1) 2+3*avail z C h p (d+1) 2≤fund z C p (d+1) 2 ∧
    paid z C p (d+2)+farther z h p (d+1) 0+3*remain z C h p (d+1)≤297:=by
  have E:ActiveAt z h i (augment p (d+1+1) u) (d+1):=
    (active _ _ _ _ _).mpr (lt_of_lt_of_eq V (nextSize z C h i p d u))
  refine ⟨(availableBeam cap g 1 (by decide) E).2,(availableBeam cap g 2 (by decide) E).2,?_⟩
  have T:=priceToEnd cap g h i p u V
  dsimp only at T
  rw [←pay_same z C (keep p d u),show addDigit p d u=augment p (d+1+1) u from rfl,at_digit] at T
  unfold remain
  rw [show d+1+1=d+2 from rfl]
  omega

theorem joint (cap:Plan z B C) (g:d+1≤B) (h:K) (p:ℤ)
    (V:included (layout z C h p d)):
    paid z C p (d+1)+
      (farther z h p (d+1) 1+farther z h p (d+1) 2+farther z h p (d+1) 0)+
      3*(avail z C h p (d+1) 1+avail z C h p (d+1) 2+remain z C h p (d+1))≤297:=by
  obtain ⟨i,u,U⟩:=V
  obtain ⟨X,Y,T⟩:=atEntry cap g h i p u U
  rw [show d+2=d+1+1 from rfl,pay_next] at T
  omega

theorem follows (cap:Plan z B C) (g:d+1≤B) (h:K) (p:ℤ) (u:K):
    Plays (fun i=>pointCode (layout z C h p d i u)
        (slack (avail z C h p (d+1) 1) (beam (loadMap (layout z C h p d)) i u 1))
        (slack (avail z C h p (d+1) 2) (beam (loadMap (layout z C h p d)) i u 2)))
      (layout z C h (addDigit p d u) (d+1)):=by
  intro i
  simp only [layoutSize,show d+2=d+1+1 from rfl,←nextRoom]
  obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) (by omega : d≤B)
  exact deck_rule P (refines (p:=p) (u:=u) cap (by omega : d≤B) P)
    (roomAt_le _ _ _ _ _ _ _) (roomAt_le _ _ _ _ _ _ _) (canPay cap h i _ g)

#print axioms joint
#print axioms follows

end Torus.Pencil.Fuse.Arbor
