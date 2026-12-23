import TorusFiveWingPanel
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem rigid_case : ∀a b c:Fin 4,∀x y:Fin 4,let M:=stripe a b c
    thick M→span M 0<9 ∨ x.val<3 ∨ y.val<3 →
      ∀j:K,M j 0=3 → holes M x y j 0<2:=by decide +kernel

theorem kind_case : ∀a:Letter,∀u:K,
    (qty a=0 ∨ qty a=3) → (qty a=3 → kind a≠5) → form a u=0 ∨ form a u=3:=by decide +kernel

theorem inherit_blocks (cap:FitsSlots 3 4 4 z) (P:hits z h i p 2=9)
    (Q:hits z h i p 3<9 ∨ 0<outside z h i p 0 1 ∨ 0<outside z h i p 0 2):
    blocks (arr z h i p 1):=by
  have B:=first_blocks cap.lip h i p
  have T:=full (d:=0) P
  have R:span (arr z h i p 0) 0<9 ∨ left z h i p 0 1<3 ∨ left z h i p 0 2<3:=by
    rw [col_count,zero_tag]
    norm_num
    unfold left;omega
  have D (j:K) (U:arr z h i p 0 j 0=3):spaceAt z h i p 0 0 j<2:=by
    obtain ⟨a,b,c,E⟩:=block_code B (line_size z h i p 0)
    unfold spaceAt
    rw [E] at R T U ⊢
    exact rigid_case a b c ⟨_,by omega⟩ ⟨_,by omega⟩ T R j U
  have Z:addDigit p 0 0=p:=by simp [addDigit]
  rw [←Z]
  intro j u
  obtain ⟨a,H⟩:=represent cap h i j (addDigit p 0 0) (by decide:0≤4)
  have J:=many (p:=p) (d:=0) (u:=0) H
  have F:=B j 0
  rw [J] at F
  have G (U:qty a=3):kind a≠5:=by
    intro W
    have X:=open_cost (p:=p) (u:=0) (d:=0) cap (by decide) H (.inr W)
    have Y:=D j (J.trans U)
    omega
  obtain ⟨w,V⟩:=H
  rw [V]
  exact kind_case a _ F G

theorem six_case : ∀a b c:Fin 4,let M:=stripe a b c
    span M 0+span M 1+span M 2=6 → space M 2 2 → ∃u:K,span M u=6:=by
  decide +kernel

theorem six (cap:FitsSlots 3 4 4 z) (B:blocks (arr z h i p 1)) (P:hits z h i p 3=6)
    (Q:0<outside z h i p 1 1 ∧ 0<outside z h i p 1 2):
    ∃u:K,tag z h i p 3 u=6:=by
  have W:=allowed cap h i p (by decide:1≤4)
  have U:space (arr z h i p 1) 2 2:=by
    intro j u H
    have:=W j u H
    unfold left at this
    omega
  have V:span (arr z h i p 1)=tag z h i p 3:=funext (col_count z h i p 1)
  have L:=census z h i p 1
  norm_num at L
  rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide,P,←V] at L
  obtain ⟨a,b,c,E⟩:=block_code B (line_size z h i p 1)
  rw [←V]
  rw [E] at U L ⊢
  exact six_case a b c L U

#print axioms inherit_blocks
#print axioms six

end Torus.Pencil.Fuse.Wing
