import TorusFiveArborPrints
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

def sheet (z:ℕ→ℤ) (p:ℤ):Map':=fun h=>Wing.strip z h p 3

theorem formSheet (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (h:K):
    span (loadMap (layout z C h p 1))=sheet z p h:=by
  rw [layoutSize]
  exact funext (total_strip _ _ _ _)

theorem sheetBeam (z:ℕ→ℤ) (p:ℤ) (h u r:K):
    farther z h (augment p 3 u) 3 r=beam (sheet z p) h u r:=by
  have P (g s:K):bulk z g (augment (augment p 3 u) 3 s) 4=Wing.strip z g p 3 (u+s):=
    sum_congr rfl fun i _=>hits_eq _ _ _ _ (aug_plus p 3 u s)
  unfold farther Wing.strip beam sheet
  rw [P,P,←sub_eq_add_neg]

theorem activeSheet (C:Policy 3) (H:0<sheet z p h u):
    Arbor.included (layout z C h (augment p 3 u) 2):=by
  obtain ⟨i,J⟩:∃i:K,0<hits z h i (augment p 3 u) 4:=by
    by_contra! L
    exact H.ne' (sum_eq_zero (s:=univ) (fun i _=>Nat.eq_zero_of_le_zero (L i)))
  obtain ⟨w,W⟩:∃w:K,0<tag z h i (augment p 3 u) 4 w:=by
    by_contra! L
    have P:=census z h i (augment p 3 u) 2
    rw [sum_eq_zero (fun k _=>Nat.eq_zero_of_le_zero (L k))] at P
    exact J.ne P
  exact ⟨i,w,lt_of_lt_of_eq W (nextSize z C h i _ 2 w).symm⟩

theorem sheetLimit (H:Plan z B C) (g:3<B) (W:0<sheet z p h u):
    beam (sheet z p) h u 1≤fund z C p 3 1 ∧ beam (sheet z p) h u 2≤fund z C p 3 2:=by
  obtain ⟨i,v,V⟩:=activeSheet C W
  obtain ⟨X,Y,_⟩:=atEntry (d:=2) H g.le h i _ v V
  have P (r:K):fund z C (augment p 3 u) 3 r=fund z C p 3 r:=
    sameFund z C 3 r (keep p 1 u).symm
  rw [show (2:ℕ)+1=3 by decide,sheetBeam,P] at X Y
  omega

theorem Couple.main (H:Couple z B C p h i u x y):
    sheet z p h u=18 ∧ sheet z p h (u+1)=0 ∧ sheet z p h (u-1)=0:=by
  have W:sheet z p h u=18:=by
    unfold sheet Wing.strip bulk
    rw [sum3 _ i]
    exact (congrArg₂ (·+·) (congrArg₂ (·+·) H.left H.right) (Wing.missing (d:=1) H.zero u))
  have J:(∑v:K,sheet z p h v)=18:=(census3 z h p).trans H.endpoints.2.2
  rw [sum3 _ u] at J
  omega

theorem Couple.funds (H:Couple z B C p h i u x y):
    fund z C p 3 1=12+sheet z p (h+1) (u+1)+sheet z p (h-1) (u-1) ∧
    fund z C p 3 2=12+sheet z p (h+1) (u-1)+sheet z p (h-1) (u+1):=by
  have T:=H.tight
  dsimp only at T
  have P (r:K):fund z C (augment p 3 u) 3 r=fund z C p 3 r:=
    sameFund z C 3 r (keep p 1 u).symm
  rw [P,P,sheetBeam,sheetBeam,beam,beam,(by decide:∀i:K,i+2=i-1) u,
    (by decide:∀i:K,i-2=i+1) u] at T
  omega

#print axioms Couple.funds

end Torus.Pencil.Fuse.Arbor
