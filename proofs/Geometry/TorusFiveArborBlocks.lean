import TorusFiveArborMark
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem blockChild (cap:Plan z B C) (lip:Lip 3 z) (P:hits z h i p 2=9)
    (Q:hits z h i p 3<9 ∨ 0<outside z h i p 0 1 ∨ 0<outside z h i p 0 2):
    blocks (arr z h i p 1):=by
  have B:=first_blocks lip h i p
  have T:=full (d:=0) P
  have R:span (arr z h i p 0) 0<9 ∨ roomAt z C h i p 0 1<3 ∨ roomAt z C h i p 0 2<3:=by
    rw [col_count,zero_tag]
    norm_num
    have X:=low_fund z C p 0 1
    have Y:=low_fund z C p 0 2
    unfold roomAt;omega
  have D (j:K) (U:arr z h i p 0 j 0=3):vacant z C h i p 0 0 j<2:=by
    obtain ⟨a,b,c,E⟩:=block_code B (line_size z h i p 0)
    unfold vacant
    have X:=roomAt_le z C h i p 0 1
    have Y:=roomAt_le z C h i p 0 2
    rw [E] at R T U ⊢
    exact rigid_case a b c ⟨_,Nat.lt_succ_iff.mpr X⟩ ⟨_,Nat.lt_succ_iff.mpr Y⟩ T R j U
  have Z:addDigit p 0 0=p:=by simp [addDigit]
  rw [←Z]
  intro j u
  obtain ⟨a,H⟩:=representation cap h i j (addDigit p 0 0) (Nat.zero_le _)
  have J:=many (p:=p) (d:=0) (u:=0) H
  have F:=B j 0
  rw [J] at F
  have G (U:qty a=3):kind a≠5:=by
    intro W
    have X:=vacantCount (p:=p) (u:=0) (d:=0) cap (Nat.zero_le _) H (.inr W)
    have Y:=D j (J.trans U)
    omega
  obtain ⟨w,V⟩:=H
  rw [V]
  exact kind_case a _ F G


#print axioms blockChild

end Torus.Pencil.Fuse.Arbor
