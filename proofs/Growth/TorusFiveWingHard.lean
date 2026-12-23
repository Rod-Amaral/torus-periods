import TorusFiveWingBanned
import TorusFiveWingThree
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem hard {a b k l v:ℕ} (T:sameDigit a b k l x y v)
    (F:noFinal k l x y v):Banned (a,b,b) x y v:=by
  intro R M E H Q G
  obtain ⟨A,B,P⟩:=T
  obtain ⟨i,U,W⟩:=arrangementOf.order R (a,b,b) E
  have V:R (i+1)=b ∧ R (i-1)=b:=W.elim id And.symm
  have D:=P _ (H.get U A) _ (H.get V.1 B) _ (H.get V.2 B)
  rw [in_order] at D
  obtain ⟨u,J,L,Y⟩:=D (Q.imp (fun q=>q.shift i) (fun q=>q.shift i))
  simp only [shiftRows,add_zero,(by decide:∀i:K,i+2=i-1) i] at J L Y
  obtain ⟨N,S,Z⟩:=G u
  obtain ⟨X,T',F'⟩:=F
  have W0:=Z i
  have W1:=Z (i+1)
  have W2:=Z (i-1)
  rw [J] at W0
  rw [L] at W1
  rw [Y] at W2
  have Q':=F' _ (W0 X) _ (W1 T') _ (W2 T')
  rw [in_order] at Q'
  exact Q' (S.shift i)

theorem cut18 : Banned (18,1793,1793) 5 9 4:=hard same18 final18
theorem cut46 : Banned (1952,1952,1952) 0 5 5:=hard same46 final46
theorem cut49 : Banned (1792,1952,1952) 0 6 5:=hard same49 final49

#print axioms cut18
#print axioms cut46
#print axioms cut49

end Torus.Pencil.Fuse.Wing
