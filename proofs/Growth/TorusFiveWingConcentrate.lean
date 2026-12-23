import TorusFiveWingLock
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

variable {R:K→ℕ}
theorem sharp_case : ∀x y z:Fin 4,
    lookup 112 (low3 x y z) (mid3 x y z) (high3 x y z)=true→x.val+y.val+z.val≤6→
    (x.val=3 ∧ y.val=3) ∨ (x.val=3 ∧ z.val=3) ∨ (y.val=3 ∧ z.val=3):=by decide +kernel

theorem concentrate (cap:FitsSlots 3 4 4 z)
    (H:Cells (arr z h i p 4) R) (N:narrow R) (V:ActiveAt z h i p 4)
    (T:27≤flow z h i p 4) (r:K) (J:0<outside z h i p 4 r):
    outside z h i p 4 r=27:=by
  have I:arr z h i p 4=matrix z h i p:=by
    funext j u
    simp only [arr,part,take,addDigit,matrix,lastSet]
    norm_num
  rw [I] at H
  obtain ⟨a,b,c,A,B,D,rfl⟩:=H.names
  let L r:Fin 4:=⟨left z h i p 4 r,by unfold left;omega⟩
  have G:=Envelope.required (Envelope.admissible cap h i p) A B D
  change key (kind a) (kind b) (kind c)=112 at N
  unfold Envelope.fits at G
  rw [N] at G
  have E:=distribute_sum z h i p (by decide:0<4)
  have f (r:K):=cover_cost cap le_rfl V r (.inr rfl)
  have f0:=f 0
  have f1:=f 1
  have f2:=f 2
  have W:=sharp_case (L 0) (L 1) (L 2) G (by unfold L;dsimp;omega)
  simp only [L] at W
  rcases digits r with rfl|rfl|rfl <;> omega

#print axioms concentrate

end Torus.Pencil.Fuse.Wing
