import TorusFiveWingToll
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def duo (a b u:K):ℕ:=(if u=a then 6 else 0)+(if u=b then 3 else 0)

def Listed (f:K→ℕ):Prop:=∃a b:K,∀u:K,f u=duo a b u
instance (f:K→ℕ):Decidable (Listed f):=by unfold Listed;infer_instance

theorem full_case : ∀a b c:Fin 4,let M:=stripe a b c
    thick M→space M 3 3→Listed (span M):=by decide +kernel

theorem listed (cap:FitsSlots 3 4 4 z) (g:d≤4)
    (H:blocks (arr z h i p d)) (B:hits z h i p (d+2)=9):
    Listed (tag z h i p (d+2)):=by
  have W:=full B
  have F:=allowed cap h i p g
  have S:space (arr z h i p d) 3 3:=by
    intro j u L
    have G:=F j u L
    unfold left at G
    omega
  obtain ⟨a,b,c,E⟩:=block_code H (fun j=>(W j).le)
  rw [←show span (arr z h i p d)=tag z h i p (d+2) from funext (col_count z h i p d),E]
  rw [E] at W S
  exact full_case a b c W S

def opposite (A B:K→ℕ) (x y:ℕ):Prop:=
   ∀u:K,toll (A u) (54-x-y+3*B u) (x+3*B (u+1)) (y+3*B (u-1)) ∧
        toll (B u) (54-x-y+3*A u) (x+3*A (u-1)) (y+3*A (u+1))
instance (A B:K→ℕ) (x y:ℕ):Decidable (opposite A B x y):=by unfold opposite;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
def joint (a b:K) : Prop:=∀c d:K,∀x y:Fin 28,
    opposite (duo a b) (duo c d) x y →
    a=b ∧ a=c ∧ a=d ∧ x.val≤9 ∧ y.val≤9
instance (a b:K):Decidable (joint a b):=by unfold joint;infer_instance

theorem tested00 : joint 0 0:=by decide +kernel
theorem tested01 : joint 0 1:=by decide +kernel
theorem tested02 : joint 0 2:=by decide +kernel

theorem oppose {A B:K→ℕ} (H:Listed A) (L:Listed B) (X:x≤27) (Y:y≤27)
    (Q:opposite A B x y):x≤9 ∧ y≤9 ∧ ∃u:K,A u=9 ∧ B u=9:=by
  obtain ⟨a,b,F⟩:=H
  obtain ⟨c,d,G⟩:=L
  have J:opposite (duo 0 (b-a)) (duo (c-a) (d-a)) x y:=by
    intro u
    have W:=Q (u+a)
    rw [add_right_comm u a 1,show u+a-1=u-1+a by ring] at W
    simp only [F,G,duo,eq_sub_iff_add_eq,show ∀v:K,v+a=a ↔ v=0 from fun v=>by simp] at W ⊢
    exact W
  have U:joint 0 (b-a):=by
    rcases digits (b-a) with e|e|e
    · rw [e];exact tested00
    · rw [e];exact tested01
    rw [e];exact tested02
  obtain ⟨P,R,T,S,V⟩:=U (c-a) (d-a) ⟨x,by omega⟩ ⟨y,by omega⟩ J
  obtain rfl:=sub_eq_zero.mp P.symm
  obtain rfl:=sub_eq_zero.mp R.symm
  obtain rfl:=sub_eq_zero.mp T.symm
  exact ⟨S,V,d,by simp [F,duo],by simp [G,duo]⟩

#print axioms oppose

end Torus.Pencil.Fuse.Wing
