import TorusFiveWingTilt
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem full (H:hits z h i p (d+2)=9):thick (arr z h i p d):=by
  intro j
  have P (u:K):#(take z h i p d u)≤3:=(card_le_univ _).trans (ZMod.card 3).le
  rw [total]
  rw [hits_count,sum3 _ j] at H
  have:=P (j+1)
  have:=P (j-1)
  have:=P j
  omega

theorem col_count (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (u:K):
    span (arr z h i p d) u=tag z h i p (d+2) u:=by
  rw [tag_count,sum3 _ 0,zero_add,show (0:K)-1=2 by decide]
  rfl

theorem loose (cap:FitsSlots 3 4 4 z) {S:K→ℕ}
    (A:Cells (arr z h i (addDigit p 2 u) 3) S):
    Refines (shapes (arr z h i p 2) 3 3 u) S:=by
  intro j
  have B:arr z h i p 2 j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
  obtain ⟨a,A',D⟩:=A j
  have L':=priced (d:=2) (p:=p) cap (by decide) A'
  have le:spaceAt z h i p 2 u j≤holes (arr z h i p 2) 3 3 j u:=by
    unfold spaceAt holes
    split_ifs <;> omega
  refine ⟨small _ _ B,A.rows j,?_⟩
  rw [D]
  apply Envelope.picks _ _ _ _ B
  unfold Eligible alt at L' ⊢
  split_ifs at L' ⊢ <;> omega

theorem arranged (cap:FitsSlots 3 4 4 z) (Q:81≤outside z h i p 2 0):
    space (arr z h i p 2) 3 3 ∧ ∀u:K,need (arr z h i p 2) 3 3 u≤6:=by
  have T:=allowed cap h i p (by decide:2≤4)
  have U (r:K):left z h i p 2 r≤3:=by unfold left;omega
  have G:space (arr z h i p 2) 3 3:=by
    intro j u L
    exact ⟨(T j u L).1.trans (U 1),(T j u L).2.trans (U 2)⟩
  have E (u:K):need (arr z h i p 2) 3 3 u≤6:=by
    by_cases J:ActiveAt z h i (addDigit p 2 u) 3
    · obtain ⟨S,A⟩:=pack cap h i (addDigit p 2 u) (by decide:2≤4)
      have L:=budget cap (by decide:0<3) (by decide) A J
      have W:=next_flow z h i 2 (keep p 2 u)
      have n:need (arr z h i p 2) 3 3 u≤Price S:=by
        exact (decrease (loose (p:=p) cap A) (by decide:0≤3) (by decide:0≤3)).1
      change flow z h i (addDigit p 2 u) 3+9*Price S≤135 at L
      change outside z h i p 2 0≤flow z h i (addDigit p 2 u) 3 at W
      omega
    have X (j:K):arr z h i p 2 j u=0:=by
      by_contra C
      obtain ⟨k,B⟩:=card_pos.mp (Nat.pos_of_ne_zero C)
      exact J ⟨j,k,B⟩
    have Y (j:K):next (arr z h i p 2) 3 3 j u=0:=by simp [next,X,top,basic,alt]
    rw [need,Y,Y,Y]
    decide +kernel
  exact ⟨G,E⟩

theorem crowded (cap:FitsSlots 3 4 4 z) (P:hits z h i p 4=9)
    (Q:81≤outside z h i p 2 0) :
    (∀u:K,0<tag z h i p 4 u) ∧ ∃v:K,4≤tag z h i p 4 v:=by
  obtain ⟨R,H⟩:=pack cap h i p (by decide:1≤4)
  obtain ⟨G,E⟩:=arranged cap Q
  obtain ⟨B,v,F⟩:=follows H (full P) G E
  exact ⟨fun u=>by rw [←col_count z h i p 2 u];exact B u,v,by rw [←col_count z h i p 2 v];exact F⟩

#print axioms crowded

end Torus.Pencil.Fuse.Wing
