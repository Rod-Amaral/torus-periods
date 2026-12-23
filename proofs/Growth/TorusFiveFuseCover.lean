import TorusFiveFuseBudget
namespace Torus.Pencil.Fuse
open Finset

variable {e f:Map} {i j k u v w r:K} {d R:ℕ}

theorem uniq (h:2≤size e i u) (k:2≤size e i v) : u=v:=by
  by_contra n
  have:=split e i n;omega

theorem pair (h:2≤size e i u) : ∃j k,j≠k ∧ e i j=u ∧ e i k=u:=by
  obtain ⟨j,hj,k,hk,n⟩:=one_lt_card.mp h
  exact ⟨j,k,n,(mem_filter.mp hj).2,(mem_filter.mp hk).2⟩

theorem cycle : ∀i:K, i=0 ∨ i=1 ∨ i=0-1:=by decide +kernel
theorem singleton : ∀a b c d:K,a≠b→a≠c→b≠c→a≠d→b≠d→c=d:=by decide +kernel
theorem affine : ∀x y a b:K,x+a=y+b→x-a=y-b→x=y:=by decide +kernel

variable (B:Bounds e f r d R) (miss:∀i j,e i j≠w)

include B miss

omit B in
theorem majority (i:K) : ∃u,2≤size e i u:=by
  have n:=miss i 0
  have s:=sides _ _ _ (by decide:(1:K)≠0) n
  obtain ⟨v,hv,ne⟩:∃v,v≠w ∧ e i 0≠v:=by
    rcases s with h|h <;> exact ⟨_,h⟩
  have g:=fill (e:=e) (i:=i) (fun j=>third _ _ _ _ ne n hv (miss i j))
  by_cases q:2≤size e i v
  · exact ⟨v,q⟩
  exact ⟨_,show 2≤size e i (e i 0) by omega⟩

theorem common : ∃u,∀i,2≤size e i u:=by
  obtain ⟨u,h⟩:=majority miss 0
  obtain ⟨v,g⟩:=majority miss 1
  obtain ⟨t,l⟩:=majority miss (0-1)
  have A:=spread B miss 0 h
  have C:=spread B miss 1 g
  have D:=spread B miss (0-1) l
  rw [zero_add] at A
  rw [show (1:K)+1=0-1 by decide,sub_self] at C
  rw [show (0:K)-1+1=0 by decide,show (0:K)-1-1=1 by decide] at D
  have ac:u=v ∨ u=t:=A.imp (fun x=>uniq x g) (fun x=>uniq x l)
  have cc:v=t ∨ v=u:=C.imp (fun x=>uniq x l) (fun x=>uniq x h)
  have dc:t=u ∨ t=v:=D.imp (fun x=>uniq x h) (fun x=>uniq x g)
  have E:u=v ∧ u=t:=by grind
  refine ⟨u,fun i=>?_⟩
  rcases cycle i with p|p|p
  · rwa [p]
  · rwa [p,E.1]
  · rwa [p,E.2]

theorem different (a:e i j=e i k) (n:j≠k):f i j≠f i k:=by
  intro b
  have g:=once B miss i j
  have h:1<same e f i (e i j) (f i j):=by
    apply one_lt_card.mpr
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,k,mem_filter.mpr ⟨mem_univ _,a.symm,b.symm⟩,n⟩
  omega

theorem avoid_unique {w':K} (h:2≤size e i u) (a:∀k,e i k=u→f i k≠v)
    (b:∀k,e i k=u→f i k≠w') : v=w':=by
  obtain ⟨j,k,n,x,y⟩:=pair h
  exact singleton _ _ _ _ (different B miss (x.trans y.symm) n)
    (a j x) (a k y) (b j x) (b k y)

theorem impossible : False:=by
  obtain ⟨u,h⟩:=common B miss
  obtain ⟨j,k,n,x,y⟩:=pair (h 0)
  obtain ⟨s,a,b⟩:=B.free 0 j (charge B miss _ _ (miss 0 j))
  obtain ⟨t,c,d⟩:=B.free 0 k (charge B miss _ _ (miss 0 k))
  rw [x] at a b
  rw [y] at c d
  exact different B miss (x.trans y.symm) n
    (affine _ _ _ _ (avoid_unique B miss (h _) a c) (avoid_unique B miss (h _) b d))

omit miss in
theorem covers (v:K) : ∃i j,e i j=v:=by
  by_contra! h
  exact impossible B h

#print axioms covers

end Torus.Pencil.Fuse
