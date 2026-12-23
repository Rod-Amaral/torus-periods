import TorusFiveArborTurn
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {m n:ℕ} {R:K→ℕ}

theorem spanInvert (M:Map') (i u:K):
    span (loadMap (reverseRows M i)) u=span (loadMap M) u:=by
  simp only [span,loadMap,reverseRows,sub_zero,(by decide:∀i:K,i-1=i+2) i,
    (by decide:∀i:K,i-2=i+1) i]
  rcases digits i with rfl|rfl|rfl <;>
    simp only [zero_add,show (1:K)+2=0 by decide,show (1:K)+1=2 by decide,
      show (2:K)+1=0 by decide,show (2:K)+2=1 by decide] <;> omega

theorem verifyRows (P:Plays R M) (H:fitsRow M x y m id)
    (Q:verifiedAt (arrangementOf R) x y m n)
    (S:verifiedAt (arrangementOf R) y x m n):displays M x y n:=by
  obtain ⟨A,B,C,L⟩:=Q
  obtain ⟨i,U,⟨V,W⟩|⟨V,W⟩⟩:=arrangementOf.order R _ rfl
  · have D:=L _ (P.get U A) _ (P.get V B) _ (P.get W C)
    rw [showAt,in_order] at D
    have T:=D (H.rotate i)
    unfold displays at T
    rw [show span (loadMap (shiftRows M i))=span (loadMap M) from funext (span_shift (loadMap M) i),
        show profileOf (shiftRows M i) x y=profileOf M x y from funext fun u=>profileRotate M x y u i] at T
    exact T
  have E:=S.2.2.2 _ (P.get U A) _ (P.get V B) _ (P.get W C)
  rw [showAt,reverse_order] at E
  have T:=E (H.invert i)
  unfold displays at T
  rw [show span (loadMap (reverseRows M i))=span (loadMap M) from funext (spanInvert M i),
      show profileOf (reverseRows M i) y x=profileOf M x y from funext fun u=>profileInvert M x y u i] at T
  exact T

#print axioms verifyRows

end Torus.Pencil.Fuse.Arbor
