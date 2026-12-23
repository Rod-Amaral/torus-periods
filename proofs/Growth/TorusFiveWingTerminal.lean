import TorusFiveWingRelaxed
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def rounded (n:ℕ):ℕ:=(n+2)/3
def terminal (k a b c:ℕ):Prop :=
  0<points k → a≤9 ∧ b≤9 ∧ c≤9 ∧ endCheck k (slot a) (slot b) (slot c)=true
instance (k a b c:ℕ):Decidable (terminal k a b c):=by unfold terminal;infer_instance

def fitsEnd (N:Map') (a b c:ℕ):Prop:=
   ∀i u:K,terminal (N i u) (a+beam (loadMap N) i u 0) (b+beam (loadMap N) i u 1)
     (c+beam (loadMap N) i u 2)
instance (N:Map') (a b c:ℕ):Decidable (fitsEnd N a b c):=by unfold fitsEnd;infer_instance

def settlement (N:Map') (v:ℕ):Prop:=
  (∃i u:K,0<points (N i u)) → ∃a b c:Fin 10,v≤a.val+b.val+c.val ∧ fitsEnd N a b c
set_option synthInstance.maxSize 5000
instance (N:Map') (v:ℕ):Decidable (settlement N v):=by unfold settlement;infer_instance

def book (z:ℕ→ℤ) (h:K) (p:ℤ) (x y:ℕ) : Map':=fun i=>childKey (arr z h i p 3) x y

theorem book_load (z:ℕ→ℤ) (h:K) (p:ℤ) (x y:ℕ):
    loadMap (book z h p x y)=counts z h p 5:=by
  funext i u
  exact (points_col (M:=arr z h i p 3) (fun _ _=>(card_le_univ _).trans (ZMod.card 3).le)
    x y u).trans (col_count z h i p 3 u)

theorem final_cell (cap:FitsSlots 3 4 4 z)
    (X:left z h i p 3 1≤x) (Y:left z h i p 3 2≤y) (A:x≤3) (B:y≤3) (u:K):
    let e (r:K):=rounded (farther z h p 4 r)+beam (loadMap (book z h p x y)) i u r
    terminal (book z h p x y i u) (e 0) (e 1) (e 2):=by
  intro e W
  change 0<loadMap (book z h p x y) i u at W
  rw [book_load] at W
  let q:=augment p 5 u
  have V:ActiveAt z h i q 4:=(active _ _ _ _ 4).mpr W
  have E (r:K):e r≤9 ∧ slot (e r)=left z h i q 4 r:=by
    have D:=cover_cost cap le_rfl V r (.inr rfl)
    have T:outside z h i q 4 r=farther z h p 4 r+3*beam (counts z h p 5) i u r:=
      at_digit z h i p 4 u r
    unfold slot e left rounded
    rw [book_load,T]
    omega
  obtain ⟨S,G⟩:=pack cap h i q (by decide:3≤4)
  have J:=relaxed (p:=p) (u:=u) cap (by decide:3≤4) (S:=S) G X Y A B
  refine ⟨(E 0).1,(E 1).1,(E 2).1,?_⟩
  rw [(E 0).2,(E 1).2,(E 2).2]
  exact final_flex cap J G

#print axioms final_cell

end Torus.Pencil.Fuse.Wing
