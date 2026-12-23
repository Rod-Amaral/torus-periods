import TorusFiveWingTable
import TorusFiveWingMono
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def mark (a b c:Letter) (j:K):ℕ:=
   if j=0 then kind a else if j=1 then kind b else kind c

theorem marked (a b c:Letter):
   Demand (mark a b c) x y=later (kind a) (kind b) (kind c) x y:=by
  simp [Demand,mark,show (2:K)≠0 by decide,show (2:K)≠1 by decide]

theorem present (M:Map') (v:K) (j u r:K):
    beam (fun j u=>M j (u+v)) j u r=beam M j (u+v) r:=by
  simp only [beam,add_right_comm u r v,show u-r+v=u+v-r by ring]

theorem transfer (A:Profile M 0 a) (B:Profile M 1 b) (D:Profile M 2 c)
    (h:space M x y) (hx:x≤3) (hy:y≤3):
    ∃u:K,Demand (mark a b c) x y≤need M x y u:=by
  obtain ⟨v,V⟩:=A
  obtain ⟨s,S⟩:=B
  obtain ⟨t,T⟩:=D
  let L:Map':=fun j u=>M j (u+v)
  have E:L=arrange a b c (s-v) (t-v):=by
    funext j u
    rcases digits j with rfl|rfl|rfl <;>
      simp only [L,arrange,V,S,T,↓reduceIte,ite_eq_right (by decide:(1:K)≠0),
        ite_eq_right (by decide:(2:K)≠0),ite_eq_right (by decide:(2:K)≠1),
        add_sub_cancel_right,show u+v-s=u-(s-v) by ring,show u+v-t=u-(t-v) by ring]
  have F:space L x y:=by
    intro j u H
    rw [show L=(fun j u=>M j (u+v)) from rfl,present,present]
    exact h j _ H
  have P:=table a b c (s-v) (t-v) ⟨x,by omega⟩ ⟨y,by omega⟩
  rw [←E] at P
  obtain ⟨u,Q⟩:=P F
  refine ⟨u+v,?_⟩
  rw [marked]
  simp only [need,next,holes,L,present] at Q ⊢
  exact Q

theorem gain {R:K→ℕ} (H:Refines R (mark a b c))
    (A:Profile M 0 a) (B:Profile M 1 b) (D:Profile M 2 c)
    (h:space M x y) (hx:x≤3) (hy:y≤3):
    ∃u:K,Demand R x y≤need M x y u:=by
  obtain ⟨u,Q⟩:=transfer A B D h hx hy
  exact ⟨u,(decrease H hx hy).2.trans Q⟩

#print axioms gain

end Torus.Pencil.Fuse.Wing
