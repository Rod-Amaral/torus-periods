import TorusFiveArborIsolate
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def need81 (B:ℕ) : Prop :=
  ∃ (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (u:K), Level z B C p ∧
    (Main (design z p) u 1 1 ∨ Main (design z p) u 9 5) ∧
      fund z C (augment p 2 u) 3 1=27 ∧ fund z C (augment p 2 u) 3 2=27

theorem Family.reduce (F:Family z B C p):need81 B:=by
  obtain ⟨i,u,_,D,E,G⟩:=F.isolate
  refine ⟨_,_,p,u,F.level i,D.imp (fun e=>e.1) (fun e=>e.1),?_,?_⟩
  · have:=loss_eq (child z i) (next4 z C i) (augment p 2 u) 1
    omega
  have:=loss_eq (child z i) (next4 z C i) (augment p 2 u) 2
  omega

/-- An arbitrary number of extra output digits is allowed here. -/
theorem longPrefix {A:ℕ} (a:5≤A) (H:Feasible 3 A (2*A+1) z)
    (P:Prefix 3 A (A-2) z):need81 A:=by
  obtain ⟨t,W⟩:=Nat.exists_eq_add_of_le a
  rw [show A=3+t+2 by omega] at H P ⊢
  rw [show 3+t+2-2=3+t by omega] at P
  obtain ⟨w,D,S,I,V⟩:=reduceWindow (a:=3) (t:=t) (d:=3) (by decide:2<3) H P
  exact (makeFamily S I V (by omega)).reduce

#print axioms Family.reduce
#print axioms longPrefix

end Torus.Pencil.Fuse.Arbor
