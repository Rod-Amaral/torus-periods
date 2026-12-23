import TorusFiveArborOrbitRayCrestProject
namespace Torus.Duplex.Ridge.Crest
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
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q → ZMod q} {W:Finset (Fin t)}


theorem Pair.freeze (S:Pair F x y P i j) (sub:T⊆rest F y P i j)
    (H:Bond F T (fun _=>True) d) (big:3≤T.card) (lt:d<a)
    (I:l∈T) (J:k∈T) (N:l≠k) (E:F.bit d l u=F.bit d k u) (v:ZMod q):
    F.bit d l u=F.bit d l v:=by
  apply (switch y x _ _ S.xy.symm).mp
  intro L
  have K:=H.section big lt (l,y,u) (k,y,u) (l,x,v) I J I trivial trivial trivial
    (by simp [Board.tag,E]) L
  have A:=S.regular (member.mp (sub I)).1
  have B:=S.regular (member.mp (sub J)).1
  have G:¬F.h (l,x,v) ≡ F.h (l,y,u) [ZMOD (q^b:ℕ)]:=
    fun e=>S.absent (sub I) v (e.trans (A u))
  have xy:=S.xy
  exact (F.ok (l,y,u) (k,y,u) (l,x,v) (by simp [N]) (by simp [xy.symm]) (by simp [N.symm])
    K (chase ((B u).trans (A u).symm) G)).2.1 rfl

theorem Pair.lock (S:Pair F x y P i j) (sub:T⊆rest F y P i j)
    (H:Bond F T (fun _=>True) d) (big:3≤T.card) (lt:d<a)
    (I:l∈T) (u v:ZMod q):F.bit d l u=F.bit d l v:=by
  by_contra Z
  have G:1<(T.erase l).card:=by rw [card_erase_of_mem I];omega
  obtain ⟨k,K,m,M,N⟩:=one_lt_card.mp G
  obtain ⟨A,B⟩:=mem_erase.mp K
  obtain ⟨C,D⟩:=mem_erase.mp M
  have E:F.bit d l u≠F.bit d k u:=fun e=>Z (S.freeze sub H big lt I B A.symm e v)
  have L:F.bit d l u≠F.bit d m u:=fun e=>Z (S.freeze sub H big lt I D C.symm e v)
  have R:F.bit d l v≠F.bit d k v:=fun e=>Z (S.freeze sub H big lt I B A.symm e u).symm
  have W:F.bit d k u=F.bit d m u:=
    (by decide:∀r s t:ZMod 2,r≠s → r≠t → s=t) _ _ _ E L
  rw [←S.freeze sub H big lt B D N W v] at R
  exact Z ((by decide:∀r s t:ZMod 2,r≠s → t≠s → r=t) _ _ _ E R)

end
end Torus.Duplex.Ridge.Crest
