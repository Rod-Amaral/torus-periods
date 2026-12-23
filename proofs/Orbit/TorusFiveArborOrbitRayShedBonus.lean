import TorusFiveArborOrbitRayShedDirect
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

open Mirror.Spin Strips
variable {S:Finset (ZMod q)} {A B:ZMod q→ZMod q} {s:ZMod 2}


theorem Single.returned (Z:Single F x y P i)
    (A:∀u∈S,tail F x i u=tail F y i 0)
    (I:Set.InjOn (fun u=>F.S (i,y,u)) (↑S)):
    q-1+S.card≤(pool F y P).card:=by
  let T:=(live F y P).erase i
  let V:=T.image (fun j=>F.S (j,y,0))
  let W:=S.image (fun u=>F.S (i,y,u))
  have D:Disjoint V W:=by
    apply disjoint_left.mpr
    intro r U R
    obtain ⟨j,J,rfl⟩:=mem_image.mp U
    obtain ⟨u,Q,E⟩:=mem_image.mp R
    exact (mem_erase.mp J).1 (Z.static (A u Q) E.symm)
  have G:V∪W⊆pool F y P:=by
    intro r R
    rcases mem_union.mp R with K|K
    · obtain ⟨j,J,rfl⟩:=mem_image.mp K
      exact pool_zero (mem_erase.mp J).2
    obtain ⟨u,U,rfl⟩:=mem_image.mp K
    exact pool_all F y P i u (fun _ _ H=>(Z.static (A u U) H).symm ▸ Z.mem)
  have E:=card_le_card G
  rw [card_union_of_disjoint D] at E
  unfold V W T at E
  rwa [card_image_of_injective _ (F.bin_inj Z.xy.symm 0),
    card_erase_of_mem Z.mem,Z.high,card_image_of_injOn I] at E

theorem Fork.cost_other (R:Fork F x y P i d s):
    q-1+(splitOff F i d s).card≤(pool F y P).card:=
  R.toSingle.returned (fun _ U=>R.stationary U) (fun _ U _ _ E=>R.unshared U E)

theorem Fork.next_cost (R:Fork F x y P i d s)
    (V:tail F x i v=tail F y i 0) (W:F.bit d i v=s):
    q+(splitOff F i d s).card≤(pool F y P).card:=by
  let T:=splitOff F i d s
  have C:v∉T:=fun I=>(mem_filter.mp I).2 W
  have A:∀u∈insert v T,tail F x i u=tail F y i 0:=by
    intro u U
    rcases mem_insert.mp U with rfl|U
    · exact V
    exact R.stationary U
  have I:Set.InjOn (fun u=>F.S (i,y,u)) (↑(insert v T)):=by
    intro u U w W E
    rcases mem_insert.mp U with rfl|U
    · rcases mem_insert.mp W with rfl|K
      · rfl
      exact (R.unshared K E.symm).symm
    exact R.unshared U E
  have L:=R.toSingle.returned A I
  rw [card_insert_of_notMem C] at L
  have :=R.big
  unfold T at L
  omega

end
end Torus.Duplex.Ridge.Peel
