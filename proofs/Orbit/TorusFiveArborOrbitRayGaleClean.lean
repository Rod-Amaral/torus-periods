import TorusFiveArborOrbitRayGaleOutside
namespace Torus.Duplex.Ridge.Gale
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


def inside (F:Board q a (b+1) t) (y:ZMod 2) (i:Fin t) (w:ZMod q) (d:ℕ)
    (k:Fin t):Prop:=F.h (k,y,0) ≡ F.h (i,y,w) [ZMOD (2^d:ℕ)]

def clean (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b)) (i j:Fin t) (w:ZMod q) (d:ℕ):=
  (Crest.rest F y P i j).filter (fun k=>¬inside F y i w d k)

theorem Rise.one (C:Rise F x y P i j d w):
    ((Crest.rest F y P i j).filter (inside F y i w d)).card≤1:=by
  apply card_le_one.mpr
  intro k K l L
  by_contra Z
  obtain ⟨A,B⟩:=mem_filter.mp K
  obtain ⟨D,E⟩:=mem_filter.mp L
  obtain ⟨M,N,Q⟩:=Crest.member.mp A
  have H:=C.toSingle.right M
  have U:=C.toSingle.right (Crest.member.mp D).1
  unfold inside at E B
  have R:¬F.h (k,x,w) ≡ F.h (k,y,0) [ZMOD (2^d:ℕ)]:=
    fun e=>C.outside N Q (e.trans B)
  have V:¬F.h (k,x,w) ≡ F.h (k,y,0) [ZMOD (q^b:ℕ)]:=
    fun e=>C.toSingle.out N.symm w (e.trans (H 0))
  have xy:=C.xy
  exact (F.ok (k,y,0) (l,y,0) (k,x,w) (by simp [Z]) (by simp [xy.symm])
    (by simp [Ne.symm Z]) (chase (E.trans B.symm) R) (chase ((U 0).trans (H 0).symm) V)).2.1 rfl

theorem Rise.size (C:Rise F x y P i j d w):
    q-3≤(clean F y P i j w d).card:=by
  have E:j∈(live F y P).erase i:=mem_erase.mpr ⟨C.ne.symm,C.mem⟩
  have L:=card_filter_add_card_filter_not (s:=Crest.rest F y P i j) (inside F y i w d)
  have U:=C.one
  have B:(Crest.rest F y P i j).card=q-1-1:=by
    rw [Crest.rest,card_erase_of_mem E,card_erase_of_mem C.toSingle.mem,C.high]
  unfold clean
  omega

end
end Torus.Duplex.Ridge.Gale
