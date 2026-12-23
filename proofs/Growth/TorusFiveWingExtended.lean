import TorusFiveWingSettled
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def lastDeck (k x y:ℕ):List Vec:=
   if min x y=0 ∧ max x y=1 then
     if k=1 then threeOrders 0 1 else if k=112 then threeOrders 0 112 else []
   else if min x y=1 ∧ max x y=3 then
     if k=122 then threeOrders 0 133 else if k=112 then
       threeOrders 0 113++sixOrders 0 1 12++threeOrders 1 2 else []
   else []

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem rigid_keys : ∀a b c:Type6,∀v w u:Bool,let g:=key a b c
    g=1 ∨ g=112 ∨ g=122 → key (pick a v) (pick b w) (pick c u)=g:=by decide +kernel

theorem late_case : ∀a b c:Letter,∀x y:Fin 4,let g:=key (kind a) (kind b) (kind c)
    lastDeck g x y≠[] → ∀r s t:K,let M:=picture a b c r s t
    space M x y → encode (childKey M x y)∈lastDeck g x y:=by decide +kernel

theorem late_rule {R S:K→ℕ} (H:Cells M S) (L:Refines R S)
    (X:x≤3) (Y:y≤3) (V:space M x y) (Q:lastDeck (classOf R) x y≠[]):
    encode (childKey M x y)∈lastDeck (classOf R) x y:=by
  have P:classOf R=1 ∨ classOf R=112 ∨ classOf R=122:=by
    unfold lastDeck at Q
    split_ifs at Q <;> first | contradiction | omega
  have E:classOf S=classOf R:=by
    obtain ⟨v,A⟩:=(L 0).2.2
    obtain ⟨w,B⟩:=(L 1).2.2
    obtain ⟨u,D⟩:=(L 2).2.2
    let T (j:K):Type6:=⟨R j,Nat.lt_succ_iff.mpr (L j).1⟩
    unfold classOf
    rw [←A,←B,←D]
    exact rigid_keys (T 0) (T 1) (T 2) v w u P
  rw [←E] at Q ⊢
  obtain ⟨a,b,c,A,B,C,rfl⟩:=H.names
  obtain ⟨r,s,t,rfl⟩:=as_picture A B C
  exact late_case a b c ⟨_,Nat.lt_succ_iff.mpr X⟩ ⟨_,Nat.lt_succ_iff.mpr Y⟩ Q r s t V

def extendable (M:Map') (x y v:ℕ):Prop :=
   ∀u:K,∃N:Map',settlement N v ∧
     ∀i:K,lastDeck (M i u) (slot x) (slot y)≠[] →
       encode (N i)∈lastDeck (M i u) (slot x) (slot y)

theorem extended {v:ℕ} (cap:FitsSlots 3 4 4 z)
    (X:3*x≤farther z h p 3 1+2) (Y:3*y≤farther z h p 3 2+2) (Z:3*v≤farther z h p 3 0+2):
    extendable (lines z h p 2) x y v:=by
  intro u
  refine ⟨_,settled_here cap X Y Z u,?_⟩
  intro i
  obtain ⟨S,P⟩:=pack cap h i (augment p 4 u) (by decide:2≤4)
  have L:=refines_at (p:=p) (u:=u) cap (by decide:2≤4) (S:=S) P
  have A:space (arr z h i (augment p 4 u) 3) (slot x) (slot y):=by
    intro j t D
    have V:=allowed cap h i _ (by decide:3≤4) j t D
    exact ⟨V.1.trans (closer X u i),V.2.trans (closer Y u i)⟩
  exact late_rule P L (by unfold slot;omega) (by unfold slot;omega) A

#print axioms extended

end Torus.Pencil.Fuse.Wing
