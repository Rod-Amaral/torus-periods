import TorusFiveSlabRoom
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)

theorem Sheet.fixed {I:Fin t→ZMod q→ZMod 2} {c:ZMod 2} (S:Sheet F I T) (odd:2<q)
    (hi:i∈T) (hj:j∈T) (ne:i≠j) (xy:x≠y)
    (A:F.Here i x l P) (B:F.Away i y l P) (C:F.Here j c l P)
    (U:I i u=x) (V:I j u=c) : ∀w,I i w=x:=by
  intro w
  by_contra n
  have E:I i w=y:= (by decide:∀r s t:ZMod 2,s≠t→ r≠s→ r=t) _ _ _ xy n
  have H:=S.lock odd hi hj ne (u:=u) (d:=l) (by rw [U,V];exact (A u).trans (C u).symm) w u
  rw [E,V] at H
  exact B w (H.trans (C u))

theorem Board.Sync.tie (H:F.Sync T d) (big:3≤T.card) (lt:d<a) (odd:2<q)
    (hi:i∈T) (hj:j∈T) (ne:i≠j) (xy:x≠y)
    (A:F.Here i x l P) (B:F.Away i y l P) (C:F.Here j y l P) (D:F.Away j x l P)
    (M:F.Moves i x l) (N:¬F.Moves j y l) (u:ZMod q) :
    F.bit d i u=F.bit d j u:=by
  by_contra Z
  let s:=x-F.bit d i u
  have U:s+F.bit d i u=x:=sub_add_cancel _ _
  have V:s+F.bit d j u=y:=by
    have V:s=y-F.bit d j u:=by
      by_contra R;exact Z ((switch x y _ _ xy).mp R)
    rw [V,sub_add_cancel]
  have S:=H.sheet big lt s
  have X:∀w,s+F.bit d i w=x:=S.fixed odd hi hj ne xy A B C U V
  have Y:∀w,s+F.bit d j w=y:=S.fixed odd hj hi ne.symm xy.symm C D A V U
  have G:=S.split odd hj hi ne.symm
  simp only [X,Y] at G
  unfold Board.Moves at N M
  push Not at N
  obtain ⟨v,w,L⟩:=M
  exact L (G.calm C A N v w)

theorem Board.Sync.bridge (H:F.Sync T d) (big:3≤T.card) (lt:d<a) (odd:2<q)
    (hi:i∈T) (hj:j∈T) (ne:i≠j) (xy:x≠y)
    (A:F.Here i x l P) (B:F.Away i y l P) (C:F.Here j x l P)
    (e:F.bit d i u=F.bit d j u) : ∀w,F.bit d i u=F.bit d i w:=by
  let s:=x-F.bit d i u
  have U:s+F.bit d i u=x:=sub_add_cancel _ _
  have V:s+F.bit d j u=x:=by rw [←e,U]
  have R:∀w,s+F.bit d i w=x:=(H.sheet big lt s).fixed odd hi hj ne xy A B C U V
  exact fun w=>add_left_cancel (U.trans (R w).symm)

#print axioms Board.Sync.tie
#print axioms Board.Sync.bridge

end Torus.Duplex.Ridge
