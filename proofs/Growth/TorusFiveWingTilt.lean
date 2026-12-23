import TorusFiveWingSight
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def span (M:Map') (u:K) := M 0 u+M 1 u+M 2 u
def unbalanced (M:Map') : Prop :=
   (∀u,0<span M u) ∧ ∃v,4≤span M v
instance (M:Map'):Decidable (unbalanced M):=by unfold unbalanced;infer_instance

def thick (M:Map'):Prop:=
   ∀j,M j 0+M j 1+M j 2=3
instance (M:Map'):Decidable (thick M):=by unfold thick;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem tilt : ∀a b c:Letter,∀s t:K,let M:=arrange a b c s t
    thick M→space M 3 3→(∀u,need M 3 3 u≤6)→unbalanced M:=by decide +kernel

theorem follows (H:Cells M R) (T:thick M) (P:space M 3 3)
    (Q:∀u,need M 3 3 u≤6):unbalanced M:=by
  obtain ⟨a,b,c,⟨v,V⟩,⟨s,S⟩,⟨t,Y⟩,_⟩:=H.names
  let L:Map':=fun j u=>M j (u+v)
  have E:L=arrange a b c (s-v) (t-v):=by
    funext j u
    rcases digits j with rfl|rfl|rfl <;>
      simp only [L,arrange,V,S,Y,↓reduceIte,ite_eq_right (by decide:(1:K)≠0),
        ite_eq_right (by decide:(2:K)≠0),ite_eq_right (by decide:(2:K)≠1),
        add_sub_cancel_right,show u+v-s=u-(s-v) by ring,show u+v-t=u-(t-v) by ring]
  have F:space L 3 3:=by
    intro j u D
    rw [show L=(fun j u=>M j (u+v)) from rfl,present,present]
    exact P j _ D
  have B:thick L:=by
    intro j
    have I:=T j
    have C:=sum3 (M j) v
    rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide] at C
    unfold L
    rw [zero_add,add_comm 1 v,(by decide:∀w:K,2+w=w-1) v]
    exact C.symm.trans I
  have D:∀u,need L 3 3 u≤6:=by
    intro u
    have X:=Q (u+v)
    simp only [need,next,holes,L,present] at X ⊢
    exact X
  have J:=tilt a b c (s-v) (t-v)
  rw [←E] at J
  obtain ⟨W,u,U⟩:=J B F D
  refine ⟨fun l=>?_,u+v,U⟩
  have Z:=W (l-v)
  simpa only [span,L,sub_add_cancel] using Z

#print axioms follows

end Torus.Pencil.Fuse.Wing
