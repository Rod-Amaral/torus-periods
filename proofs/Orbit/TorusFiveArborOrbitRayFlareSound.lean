import TorusFiveArborOrbitRayFlareTight
namespace Torus.Duplex.Ridge.Flare
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def sound (F:Board q a (b+1) t) (x y:ZMod 2) (i j:Fin t):Finset (ZMod q):=
  univ.filter (fun u=>tail F x i u=tail F y j 0 ∧ F.ordinate (i,x) u=F.ordinate (j,y) u)

def missed (F:Board q a (b+1) t) (x y:ZMod 2) (i j:Fin t):Finset (ZMod q):=
  univ.filter (fun u=>tail F x i u=tail F y j 0 ∧ F.ordinate (i,x) u≠F.ordinate (j,y) u)

theorem Cheap.limit (Z:Cheap F x y P i h n s) (J:j∈live F y P):
    (missed F x y i j).card≤loss h n s:=
  Patch.bound (F:=F) (P:=P) (x:=x) (y:=y) (i:=i) (j:=j) (h:=h) (n:=n) (s:=s)
    ⟨Z,J,fun _ H=>(mem_filter.mp H).2.1,fun _ H=>(mem_filter.mp H).2.2⟩

theorem Cheap.supply (Z:Cheap F x y P i h n s):
    ∃j∈live F y P,i≠j ∧
      q≤(sound F x y i i).card+(sound F x y i j).card+2*loss h n s:=by
  obtain ⟨j,J,N,H⟩:=Z.toSingle.two_slots
  refine ⟨j,J,N,?_⟩
  let V:=fun l=>sound F x y i l ∪ missed F x y i l
  have B (l u) (L:tail F x i u=tail F y l 0):u∈V l:=by
    by_cases D:F.ordinate (i,x) u=F.ordinate (l,y) u
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,L,D⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,L,D⟩)
  have E:univ⊆V i ∪ V j:=fun u _=>mem_union.mpr ((H u).imp (B i u) (B j u))
  have C:=(card_le_card E).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  rw [card_univ,ZMod.card] at C
  have M:=Z.limit J
  have L:=Z.limit Z.toSingle.mem
  omega

theorem opposite (S:Single F x y P i) (J:j∈live F y P)
    (I:u∈sound F x y i j):
    F.E (j,y,u)=F.E (i,x,u):=
  Weighted.near (S.right J) S.here
    ((S.calm J u 0).trans (mem_filter.mp I).2.1.symm)

theorem unique_x (S:Single F x y P i) (J:j∈live F y P)
    (I:u∈sound F x y i j) (E:F.S (i,x,u)=F.S (i,x,v)):u=v:=by
  have G:=(mem_filter.mp I).2.2
  have H:=Weighted.near S.here S.here (S.trit E).symm
  by_contra N
  have xy:=S.xy
  apply forbid (i:=pos (i,x) u) (j:=pos (i,x) v) (k:=pos (j,y) u)
    (by simp [pos,N]) (by simp [pos,xy]) (by simp [pos,xy]) (Or.inl rfl)
    (Fair.twin E) H (opposite S J I)
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  simp [Parabola.pt,det,G]

theorem unique_y (S:Single F x y P i) (J:j∈live F y P)
    (I:u∈sound F x y i j) (E:F.S (j,y,u)=F.S (j,y,v)):u=v:=by
  have G:=(mem_filter.mp I).2.2
  have H:=Weighted.near (S.right J) (S.right J) (S.calm J v u)
  by_contra N
  have xy:=S.xy
  apply forbid (i:=pos (j,y) u) (j:=pos (j,y) v) (k:=pos (i,x) u)
    (by simp [pos,N]) (by simp [pos,xy.symm]) (by simp [pos,xy.symm]) (Or.inl rfl)
    (Fair.twin E) H (opposite S J I).symm
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  simp [Parabola.pt,det,G]

end
end Torus.Duplex.Ridge.Flare
