import TorusFiveArborTravel
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {m:ℕ} {F:ℕ→ℕ}

theorem fitsRow.rotate (H:fitsRow M x y m F) (i:K):
    fitsRow (shiftRows M i) x y m F:=by
  intro j u
  simpa only [roomFor,shiftRows,loadMap,beam,add_assoc,add_sub_assoc] using H (i+j) u

theorem flipped (M:Map') (i j u r:K):
    beam (loadMap (reverseRows M i)) j u r=beam (loadMap M) (i-j) u (-r):=by
  simp only [beam,loadMap,reverseRows,sub_neg_eq_add,←sub_eq_add_neg,sub_add_eq_sub_sub,
    sub_sub_eq_add_sub]
  rw [add_comm]
  ring_nf

theorem fitsRow.invert (H:fitsRow M x y m F) (i:K):
    fitsRow (reverseRows M i) y x m F:=by
  intro j u G
  obtain ⟨A,B,C⟩:=H (i-j) u G
  unfold roomFor
  rw [flipped,flipped,flipped,neg_zero,show -(1:K)=2 by decide,show -(2:K)=1 by decide,asks]
  exact ⟨B,A,C⟩

theorem profileRotate (M:Map') (x y:ℕ) (u i:K):
    profileOf (shiftRows M i) x y u=profileOf M x y u:=by
  have E:stepCode (shiftRows M i) x y u=fun j=>stepCode M x y u (i+j):=by
    funext j
    simp only [stepCode,loadMap,beam,shiftRows,add_assoc,add_sub_assoc]
  unfold profileOf
  rw [E,order_shift']

theorem orderReverse (f:K→ℕ) (i:K):
    arrangementOf (fun j=>f (i-j))=arrangementOf f:=by
  have E:arrangementOf (fun j=>f (i-j))=arrangementOf (fun j=>f (i+j)):=by
    simp only [arrangementOf,add_zero,sub_zero,(by decide:∀i:K,i-1=i+2) i,
      (by decide:∀i:K,i-2=i+1) i,Prod.mk.injEq,mid3,low3,high3]
    omega
  exact E.trans (order_shift' f i)

theorem profileInvert (M:Map') (x y:ℕ) (u i:K):
    profileOf (reverseRows M i) y x u=profileOf M x y u:=by
  have E:stepCode (reverseRows M i) y x u=fun j=>stepCode M x y u (i-j):=by
    funext j
    simp only [stepCode,flipped,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
    unfold reverseRows pointCode
    rw [min_comm,max_comm]
  unfold profileOf
  rw [E,orderReverse]

#print axioms profileInvert

end Torus.Pencil.Fuse.Arbor
