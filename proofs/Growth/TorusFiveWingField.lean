import TorusFiveWingDeckCheck
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def field (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ) (u i:K):ℕ:=
   let q:=addDigit p d u
   pointCode (future z h i p d u) (left z h i q (d+1) 1) (left z h i q (d+1) 2)

def score (M:Map') (x y:ℕ) (u i:K):ℕ:=
   pointCode (M i u) (slot (x+beam (loadMap M) i u 1)) (slot (y+beam (loadMap M) i u 2))

def Plays (f:K→ℕ) (M:Map'):Prop:=∀i,deck (f i)≠[] → encode (M i)∈deck (f i)

theorem refines_at (cap:FitsSlots 3 4 4 z) (g:d≤4) {S:K→ℕ}
    (H:Cells (arr z h i (addDigit p d u) (d+1)) S):
    Refines (shapes (arr z h i p d) (left z h i p d 1) (left z h i p d 2) u) S:=by
  intro j
  have B:arr z h i p d j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
  obtain ⟨a,A,D⟩:=H j
  refine ⟨small _ _ B,H.rows j,?_⟩
  rw [D]
  exact Envelope.picks _ _ _ (priced (d:=d) (p:=p) cap g A) B

theorem plays (cap:FitsSlots 3 4 4 z) (h:K) (p:ℤ) (u:K) (g:d<4):
    Plays (field z h p d u) (lines z h (addDigit p d u) (d+1)):=by
  intro i
  obtain ⟨S,H⟩:=pack cap h i (addDigit p d u) g.le
  have T (r:K):left z h i (addDigit p d u) (d+1) r≤3:=by unfold left;omega
  exact deck_rule H (refines_at (p:=p) (u:=u) cap g.le H) (T 1) (T 2)
    (allowed cap h i _ (by omega:d+1≤4))

theorem second_field (X:farther z h p 2 1=3*x) (Y:farther z h p 2 2=3*y) (u:K):
    field z h p 1 u=score (lines z h p 1) x y u:=by
  funext i
  unfold field score
  rw [load_lines]
  change pointCode (future z h i p 1 u) (left z h i (augment p 3 u) 2 1)
    (left z h i (augment p 3 u) 2 2)=_
  simp only [lines,left,at_digit z h i p 2 u,X,Y,slot,mul_add,show (1:ℕ)+2=3 by decide]

#print axioms plays
#print axioms second_field

end Torus.Pencil.Fuse.Wing
