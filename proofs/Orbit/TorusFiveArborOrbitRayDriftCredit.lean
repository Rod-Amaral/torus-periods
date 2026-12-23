import TorusFiveArborOrbitRayDriftTrack
namespace Torus.Duplex.Ridge.Drift
open Halo (price)
open Crest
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


def pulse (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b)) (i j:Fin t)
    (u:ZMod q):Finset (ZMod (2^a)):=
  (extras F y P i j u).image (fun l=>F.S (l,y,u))

theorem apart {g:Pick t q} (G:Track F P i j g c):
    Disjoint (Weighted.range F g y) (pulse F y P i j u):=by
  apply disjoint_left.mpr
  intro r R E
  obtain ⟨v,_,H⟩:=mem_image.mp R
  obtain ⟨l,L,B⟩:=mem_image.mp E
  exact (mem_filter.mp L).2 (mem_filter.mpr
    ⟨mem_univ _,g y v,G.row _ _,v,B.trans H.symm⟩)

theorem benefit (S:Pair F x y P i j) (u:ZMod q):
    2*q+(extras F y P i j u).card≤(stash (rot F u) y (live F y P)).card:=by
  obtain ⟨g,G⟩:=S.trace (.inl rfl)
  obtain ⟨h,H⟩:=S.trace (.inr rfl)
  have N:tail F y i 0≠tail F y j 0:=fun e=>S.ne (Weighted.unique S.odd
    (S.base (.inl rfl)) (S.base (.inr rfl)) e)
  have I:pulse F y P i j u⊆stash (rot F u) y (live F y P):=by
    intro r E
    obtain ⟨k,M,rfl⟩:=mem_image.mp E
    exact baseline (member.mp (mem_filter.mp M).1).1 u
  have E:=(card_le_card (union_subset (union_subset (track G S.odd S.xy.symm u)
    (track H S.odd S.xy.symm u)) I))
  have D:17≤q:=by have :=S.big;omega
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨apart G,apart H⟩),
    card_union_of_disjoint (G.split H N S.xy.symm),G.price D S.xy.symm,
    H.price D S.xy.symm,←two_mul,pulse,card_image_of_injective _ (F.bin_inj S.xy.symm u)] at E
  exact E

theorem credit (S:Pair F x y P i j):
    q*(4*q+q/4000)≤fee F x (live F x P)+fee F y (live F y P):=by
  have E (u:ZMod q) :
      4*q+(extras F y P i j u).card≤
        (stash (rot F u) x (live F x P)).card+(stash (rot F u) y (live F y P)).card:=by
    have :=S.big
    have A:=two S.toSwap (by omega) S.xy u
    have B:=benefit S u
    omega
  have L:=sum_le_sum (s:=univ) (fun u _=>E u)
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,sum_add_distrib] at L
  rw [mul_add]
  exact (Nat.add_le_add_left S.bonus _).trans L

end
end Torus.Duplex.Ridge.Drift
