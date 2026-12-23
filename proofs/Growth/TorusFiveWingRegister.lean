import TorusFiveWingCatalog
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem select (a:Letter) (H:kind a=5):∃b:Bool,a=fork b:=
  (by decide:∀a:Letter,kind a=5→∃b:Bool,a=fork b) _ H

theorem upper_hit (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ):hits z h i p (d+2)≤9:=by
  rw [hits_count,sum3 _ 0]
  have F (j:K):#(take z h i p d j)≤3:=(card_le_univ _).trans (ZMod.card 3).le
  have:=F 0
  have:=F (0+1)
  have:=F (0-1)
  omega

def future (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) :=
   childKey (arr z h i p d) (left z h i p d 1) (left z h i p d 2)

theorem future_size (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (u:K):
    points (future z h i p d u)=tag z h i p (d+2) u:=
  (points_col (M:=arr z h i p d) (fun _ _=>(card_le_univ _).trans (ZMod.card 3).le)
    _ _ u).trans (col_count z h i p d u)

theorem register (H:Feasible 3 4 9 z) (P:hits (trim z) h i p 2=9):
    registered (token (hits (trim z) h i p 3) (left (trim z) h i p 1 1)
      (left (trim z) h i p 1 2)) (future (trim z) h i p 1)=true:=by
  have cap:FitsSlots 3 4 4 (trim z):=Feasible.slots (b:=4) (by decide:0<4) H
  have S:=allowed cap h i p (by decide:1≤4)
  let L (r:K):Fin 4:=⟨left (trim z) h i p 1 r,by unfold left;omega⟩
  unfold future
  rcases (upper_hit (trim z) h i p 1).eq_or_lt with E|E
  · obtain ⟨R,A⟩:=pack cap h i p (by decide:0≤4)
    obtain ⟨a,b,c,F,G,B,_⟩:=A.names
    obtain ⟨r,rfl⟩:=select a (last_letter H E F)
    obtain ⟨s,rfl⟩:=select b (last_letter H E G)
    obtain ⟨t,rfl⟩:=select c (last_letter H E B)
    obtain ⟨u,v,w,J⟩:=as_picture F G B
    change hits (trim z) h i p 3=9 at E
    rw [E,J]
    rw [J] at S
    exact whole_case r s t u v w (L 1) (L 2) S
  have B:=inherit_blocks cap P (.inl E)
  obtain ⟨a,b,c,D⟩:=block_code B (line_size _ _ _ _ _)
  have V:span (arr (trim z) h i p 1) 0+span (arr (trim z) h i p 1) 1+
      span (arr (trim z) h i p 1) 2=hits (trim z) h i p 3:=by
    have Q:=census (trim z) h i p 1
    rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide] at Q
    rw [col_count,col_count,col_count]
    exact Q
  rw [←V,D]
  rw [D] at S V
  exact partial_case a b c (L 1) (L 2) (V.trans_lt E) S

#print axioms register

end Torus.Pencil.Fuse.Wing
