import TorusFiveArborOrbitRayCairnClash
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


def survives (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b))
    (j:Fin t) (u:ZMod q):Prop:=∀k,F.S (k,y,0)=F.S (j,y,u) → k∈live F y P

def retain (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b)) (i j:Fin t):=
  (sound F x y i j).filter (survives F y P j)

theorem loss (C:Rise F x y P i j d w):
    (sound F x y i j).card≤(retain F x y P i j).card+1:=by
  let A:=sound F x y i j
  let B:=survives F y P j
  have E: (A.filter (fun u=>¬B u)).card≤1:=by
    apply card_le_one.mpr
    intro u U v V
    obtain ⟨I,M⟩:=mem_filter.mp U
    obtain ⟨J,N⟩:=mem_filter.mp V
    unfold B survives at M N
    push Not at M N
    obtain ⟨k,X,K⟩:=M
    obtain ⟨l,Y,L⟩:=N
    obtain ⟨e,G⟩:=snagged C I K X
    obtain ⟨h,H⟩:=snagged C J L Y
    have Z:k=l:=(le_total e h).elim (clash C G H) (fun d=>(clash C H G d).symm)
    subst l
    exact unique_y C.toSingle C.mem I (X.symm.trans Y)
  have :=card_filter_add_card_filter_not (s:=A) B
  change A.card≤(A.filter B).card+1
  omega

theorem anchor (C:Rise F x y P i j d w) (u:ZMod q):
    F.h (j,x,u) ≡ F.h (i,y,w) [ZMOD (2^d:ℕ)]:=by
  by_contra Z
  have M:=C.near (z:=y) (z':=y) (.inr rfl) (.inl rfl) C.active C.active
  have V:¬F.h (j,x,u) ≡ F.h (i,y,w) [ZMOD (q^b:ℕ)]:=
    fun L=>C.toSingle.out C.ne u (L.trans (C.other w))
  have ij:=C.ne
  have xy:=C.xy
  exact (F.ok (i,y,w) (j,y,w) (j,x,u) (by simp [ij]) (by simp [ij]) (by simp [xy.symm])
    (chase M Z) (chase ((C.toSingle.right C.mem w).trans (C.other w).symm) V)).2.2 rfl

end
end Torus.Duplex.Ridge.Cairn
