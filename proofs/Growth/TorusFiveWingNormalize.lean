import TorusFiveWingForms
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem order_shift (f:K→ℕ) (u:K):
    arrangementOf (fun i=>f (i+u))=arrangementOf f:=by
  rcases digits u with rfl|rfl|rfl
  · simp
  · simp only [arrangementOf,zero_add,show (1:K)+1=2 by decide,show (2:K)+1=0 by decide,
      Prod.mk.injEq,mid3,high3,low3]
    omega
  simp only [arrangementOf,zero_add,show (1:K)+2=0 by decide,show (2:K)+2=1 by decide,
    Prod.mk.injEq,mid3,high3,low3]
  omega

theorem order_shift' (f:K→ℕ) (u:K):arrangementOf (fun i=>f (u+i))=arrangementOf f:=by
  simpa only [add_comm _ u] using order_shift f u

theorem span_shift (M:Map') (i u:K):span (shiftRows M i) u=span M u:=by
  have E:=sum3 (fun j=>M j u) i
  rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide] at E
  simpa only [span,shiftRows,add_zero,(by decide:∀i:K,i+2=i-1) i] using E.symm

theorem row_shift (M:Map') (x y:ℕ) (i:K):record (shiftRows M i) x y=record M x y:=by
  have E (u:K):score (shiftRows M i) x y u=fun j=>score M x y u (i+j):=by
    funext j
    simp only [score,beam,loadMap,shiftRows,add_assoc,add_sub_assoc]
  have F:cardId (shiftRows M i) x y=cardId M x y:=by
    funext u
    rw [cardId,cardId,E,order_shift']
    exact congrArg (fun n=>100*n+ruleId (arrangementOf (score M x y u)) rulebook)
      (span_shift (loadMap M) i u)
  rw [record,record,F]

def shiftCols (M:Map') (v:K):Map':=fun i u=>M i (u+v)

theorem col_shift (M:Map') (x y:ℕ) (v:K):record (shiftCols M v) x y=record M x y:=by
  have E (u:K):score (shiftCols M v) x y u=score M x y (u+v):=by
    funext j
    simp only [score,beam,loadMap,shiftCols,add_right_comm u _ v,show u-1+v=u+v-1 by ring,
      show u-2+v=u+v-2 by ring]
  have F:cardId (shiftCols M v) x y=fun u=>cardId M x y (u+v):=by
    funext u
    rw [cardId,cardId,E];rfl
  rw [record,record,F,order_shift]

theorem within.cols (H:within M x y) (v:K):within (shiftCols M v) x y:=by
  intro i u
  simpa only [shiftCols,beam,loadMap,add_right_comm u _ v,show u-1+v=u+v-1 by ring,
    show u-2+v=u+v-2 by ring,show u-0+v=u+v-0 by ring] using H i (u+v)

theorem registered_shift {n:ℕ} {f:K→ℕ} (H:registered n f=true) (v:K):
    registered n (fun u=>f (u+v))=true:=by
  let G (t:Vec):=catalog n t.1 t.2.1 t.2.2
  change G (arrangementOf f)=true at H
  change G (arrangementOf (fun u=>f (u+v)))=true
  rwa [order_shift]

#print axioms row_shift
#print axioms col_shift

end Torus.Pencil.Fuse.Wing
