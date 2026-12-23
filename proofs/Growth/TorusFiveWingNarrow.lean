import TorusFiveWingForced
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def special (M:Map') (u:K) :=
   key (next M 3 3 0 u) (next M 3 3 1 u) (next M 3 3 2 u)=112
instance (M:Map') (u:K):Decidable (special M u):=by unfold special;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem mark112 : ∀a b c:Letter,∀s t:K,let M:=arrange a b c s t
    thick M→space M 3 3→(∀u,need M 3 3 u≤6)→∃v:K,special M v:=by decide +kernel

theorem special_at (H:Cells M R) (T:thick M) (P:space M 3 3)
    (Q:∀u,need M 3 3 u≤6):∃v:K,special M v:=by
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
  have J:=mark112 a b c (s-v) (t-v)
  rw [←E] at J
  obtain ⟨u,U⟩:=J B F D
  refine ⟨u+v,?_⟩
  simp only [special,next,holes,L,present] at U ⊢
  exact U

def narrow (S:K→ℕ):Prop:=key (S 0) (S 1) (S 2)=112

theorem locked : ∀a b c:Type6,∀x y z:Bool,key a b c=112→
    key (pick a x) (pick b y) (pick c z)=112:=by decide +kernel

theorem narrow_of {R S:K→ℕ} (H:Refines R S) (N:narrow R):narrow S:=by
  let A (i:K):Type6:=⟨R i,Nat.lt_succ_iff.mpr (H i).1⟩
  obtain ⟨a,E⟩:=(H 0).2.2
  obtain ⟨b,F⟩:=(H 1).2.2
  obtain ⟨c,G⟩:=(H 2).2.2
  unfold narrow
  rw [←E,←F,←G]
  exact locked (A 0) (A 1) (A 2) a b c N

#print axioms special_at

end Torus.Pencil.Fuse.Wing
