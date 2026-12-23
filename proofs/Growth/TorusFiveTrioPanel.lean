import TorusFiveTrioMass
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem left_match (H:Label z) (hz:Lip 3 z) (flat:¬Active (root 3 z))
    (p:pair (frequent H) (single H) i) (e:color z i j=frequent H i) (r:T) :
    cross 1 2 r z i j.val=col0 (next z (i+1) (H.A (i+1))) (next z (i+1) (H.B (i+1)))
      (next z (i-1) (H.C (i-1))) (next z i j) r := by
  rw [third hz flat,e,p.1,H.cell_pair,←p.1,p.2.1,H.cell_single]
  rfl

theorem right_match (H:Label z) (hz:Lip 3 z) (flat:¬Active (root 3 z))
    (p:pair (frequent H) (single H) i) (e:color z (i+1) j=frequent H (i+1)) (r:T) :
    cross 1 2 r z (i+1) j.val=col1 (next z i (H.A i)) (next z i (H.B i))
      (next z (i-1) (H.C (i-1))) (next z (i+1) j) r := by
  have v:∀i:T,i+1+1=i-1:=by decide
  rw [third hz flat,v i,add_sub_cancel_right,e,←p.1,H.cell_pair,p.2.1,H.cell_single]
  rfl

theorem third_limit (H:Label z) (h:Feasible 3 2 5 z) (flat:¬Active (root 3 z))
    (p:pair (frequent H) (single H) i) (r:T) :
    col2 (next z i (H.A i)) (next z i (H.B i)) (next z (i+1) (H.A (i+1)))
      (next z (i+1) (H.B (i+1))) (next z (i-1) (H.C (i-1))) r ≤3 := by
  have k:=(H.C (i-1)).val_lt
  have K:(H.C (i-1)).val<3^1:=by simpa using k
  have g:=top_limit (a:=1) (d:=2) h.free (by decide) (put_lt (i-1) K) r
  have v:∀i:T,i-1-1=i+1:=by decide
  rw [load_step h.lip,third h.lip flat,sub_add_cancel,v i,show color z (i-1) (H.C (i-1))=
    frequent H i from p.2.1.symm,H.cell_pair,p.1,H.cell_pair] at g
  exact le_trans (Nat.le_add_right _ _) g

#print axioms third_limit

end Torus.Pencil.Trio
