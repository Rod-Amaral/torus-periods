import TorusFiveEnvFlex
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

def code (z:ℕ→ℤ) (h i:K) (p:ℤ) (j:K):Type6:=
  ⟨top (tally z h i p j) (free z h i p j),by
    have H:=row_size h i j p z
    rw [count]
    unfold top basic alt
    split_ifs <;> omega⟩

theorem choose (cap:FitsSlots 3 4 4 z) (H:Profile (matrix z h i p) j a) :
    ∃b:Bool,pick (code z h i p j) b=kind a:=
  picks _ _ _ (eligible cap H) (by rw [count];exact row_size h i j p z)

theorem compressed (cap:FitsSlots 3 4 4 z) (h i:K) (p:ℤ) :
    let T:=code z h i p
    let C:=room z h i p
    flex (key (T 0) (T 1) (T 2)) (low3 (C 0) (C 1) (C 2))
      (mid3 (C 0) (C 1) (C 2)) (high3 (C 0) (C 1) (C 2))=true:=by
  intro T C
  obtain ⟨a,b,c,A,B,D,F⟩:=terminal cap h i p
  obtain ⟨u,U⟩:=choose cap A
  obtain ⟨v,V⟩:=choose cap B
  obtain ⟨w,W⟩:=choose cap D
  have E:∀r,C r≤3:=(admissible cap h i p).bounded
  have R:=E 0
  have S:=E 1
  have L:=E 2
  let X:Cap:=⟨low3 (C 0) (C 1) (C 2),by unfold low3;omega⟩
  let Y:Cap:=⟨mid3 (C 0) (C 1) (C 2),by unfold mid3 low3 high3;omega⟩
  let Z:Cap:=⟨high3 (C 0) (C 1) (C 2),by unfold high3;omega⟩
  have h1:X.val≤Y.val:=by simp only [X,Y,mid3,low3,high3];omega
  have h2:Y.val≤Z.val:=by simp only [Y,Z,mid3,low3,high3];omega
  apply (pareto (T 0) (T 1) (T 2) X Y Z h1 h2).mpr
  refine ⟨u,v,w,?_⟩
  unfold T
  rw [U,V,W]
  exact F

#print axioms compressed

end Torus.Pencil.Fuse.Envelope
