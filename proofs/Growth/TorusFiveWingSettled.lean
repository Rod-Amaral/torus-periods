import TorusFiveWingTerminal
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem census4 (z:ℕ→ℤ) (h:K) (p:ℤ):
    (∑u:K,strip z h p 4 u)=bulk z h p 4:=by
  unfold strip bulk
  rw [sum_comm]
  exact sum_congr rfl fun i _=>census z h i p 2

theorem total4 (z:ℕ→ℤ) (h:K) (p:ℤ):
    farther z h p 4 0+farther z h p 4 1+farther z h p 4 2=
    bulk z (h+1) p 4+bulk z (h-1) p 4:=by
  rw [←census4,←census4,sum3 _ 0,sum3 _ 0]
  simp only [farther,zero_add,neg_zero,show (0:K)-1=2 by decide,
      show -(1:K)=2 by decide,show -(2:K)=1 by decide]
  omega

theorem settled {v:ℕ} (cap:FitsSlots 3 4 4 z)
    (X:∀i:K,left z h i p 3 1≤x) (Y:∀i:K,left z h i p 3 2≤y) (A:x≤3) (B:y≤3)
    (Z:3*v≤bulk z (h+1) p 4+bulk z (h-1) p 4+2):
    settlement (book z h p x y) v:=by
  rintro ⟨i,u,U⟩
  let F (r:K):=rounded (farther z h p 4 r)
  have L:fitsEnd (book z h p x y) (F 0) (F 1) (F 2):=
    fun j w=>final_cell cap (X j) (Y j) A B w
  have P:=L i u U
  have T:=total4 z h p
  refine ⟨⟨F 0,by omega⟩,⟨F 1,by omega⟩,⟨F 2,by omega⟩,?_,L⟩
  change v≤F 0+F 1+F 2
  unfold F rounded;omega

theorem closer {s:ℕ} (H:3*s≤farther z h p 3 r+2) (u i:K):
    left z h i (augment p 4 u) 3 r≤slot s:=by
  unfold left slot
  rw [at_digit z h i p 3 u r];omega

theorem settled_here {v:ℕ} (cap:FitsSlots 3 4 4 z)
    (X:3*x≤farther z h p 3 1+2) (Y:3*y≤farther z h p 3 2+2) (Z:3*v≤farther z h p 3 0+2)
    (u:K):
    settlement (book z h (augment p 4 u) (slot x) (slot y)) v:=by
  have E (g:K):bulk z g (augment p 4 u) 4=bulk z g p 4:=
    sum_congr rfl fun i _=>hits_eq z g i 4 (keep p 2 u).symm
  apply settled cap (closer X u) (closer Y u) (by unfold slot;omega) (by unfold slot;omega)
  rw [E,E]
  rw [zero_far] at Z
  exact Z

#print axioms settled_here

end Torus.Pencil.Fuse.Wing
