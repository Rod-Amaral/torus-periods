import TorusFiveArborOrbitRayCairnAnchor
namespace Torus.Duplex.Ridge.Cairn
open Gale (Rise Visit clean)
open Halo (price)
open Flare
open Halo (block in_block)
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


def rescue (F:Board q a (b+1) t) (y:ZMod 2) (T:Finset (Fin t)):Finset (ZMod (2^a)):=
  univ.filter (fun r=>∃x P i j d w, Rise F x y P i j d w ∧ live F y P⊆T ∧
    ∃u∈retain F x y P i j,F.S (j,y,u)=r)

def vault (F:Board q a (b+1) t) (y:ZMod 2) (T:Finset (Fin t)):Finset (ZMod (2^a)):=
  stash F y T ∪ rescue F y T

theorem cover (F:Board q a (b+1) t) (y:ZMod 2) (T:Finset (Fin t)):
    (stash F y T).card≤(vault F y T).card:=card_le_card subset_union_left

theorem expand (F:Board q a (b+1) t) (y:ZMod 2) (H:T⊆W):
    vault F y T⊆vault F y W:=by
  apply union_subset_union (stash_mono F y H)
  intro r R
  obtain ⟨x,P,i,j,d,w,C,V,B⟩:=(mem_filter.mp R).2
  exact mem_filter.mpr ⟨mem_univ _,x,P,i,j,d,w,C,V.trans H,B⟩

theorem disjoint_old (F:Board q a (b+1) t) (y:ZMod 2) (D:Disjoint T W):
    Disjoint (rescue F y T) (stash F y W):=by
  apply disjoint_left.mpr
  intro r R Z
  obtain ⟨x,P,i,j,d,w,C,H,u,U,rfl⟩:=(mem_filter.mp R).2
  rcases (mem_filter.mp Z).2 with ⟨k,K,E⟩|⟨e,A,_,B⟩
  · exact disjoint_left.mp D (H ((mem_filter.mp U).2 _ E)) K
  exact disjoint_left.mp D (H C.mem) (B j u (Halo.down A _).symm)

variable {z:ZMod 2} {Q:ZMod (q^b)} {w':ZMod q}

theorem nest (C:Rise F x y P i j d w) (A:Rise F z y Q k l e w')
    (I:u∈sound F x y i j) (J:v∈sound F z y k l) (E:F.S (j,y,u)=F.S (l,y,v))
    (L:d≤e):l=i ∨ l=j:=by
  by_contra! Z
  have B:x=z:=(by decide:∀r s t:ZMod 2,r≠t → s≠t → r=s) _ _ _ C.xy A.xy
  subst z
  have H:=C.near (z:=y) (z':=y) (.inr rfl) (.inl rfl) I C.active
  have D:=A.near (z:=y) (z':=y) (.inr rfl) (.inl rfl) J A.active
  have X:F.h (l,y,v) ≡ F.h (j,y,u) [ZMOD (2^a:ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp E.symm
  exact C.outside Z.1 Z.2 ((baseEq L ((anchor A w).trans D.symm)).trans
    ((baseEq C.lt.le X).trans H))

end
end Torus.Duplex.Ridge.Cairn
