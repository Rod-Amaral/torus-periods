import TorusFiveArborOrbitRayShedClass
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


theorem Single.three (Z:Single F x y P i):3≤(pool F x P).card:=by
  by_contra! L
  obtain ⟨d,s,R⟩:=Z.fork
  obtain ⟨⟨r,H⟩,⟨z,G⟩⟩:=R.both (by omega)
  have A:=Z.monochrome H
  have B:=Z.monochrome G
  have C:=sizes F i d s
  have :=Z.big
  have D:(splitOff F i d s).card≤1:=by
    apply card_le_one.mpr
    intro u U v V
    exact R.different (by omega) U V ((H u U).trans (H v V).symm)
  omega

theorem Fork.cost (R:Fork F x y P i d s) (H:(splitOff F i d s).card+2<q):
    (splitOff F i d s).card+1≤(pool F x P).card:=by
  obtain ⟨v,V⟩:=R.toSingle.other_side
  have W:=R.moved v V
  let f:ZMod q→ZMod (2^a):=fun u=>F.S (i,x,u)
  have I:Set.InjOn f (↑(splitOff F i d s)):=fun _ U _ J e=>R.different H U J e
  have J:f v∉(splitOff F i d s).image f:=by
    intro N
    obtain ⟨u,U,E⟩:=mem_image.mp N
    exact (mem_filter.mp U).2 ((R.shared E).trans W)
  rw [←card_image_of_injOn I,←card_insert_of_notMem J]
  apply card_le_card
  intro r G
  rcases mem_insert.mp G with rfl|K
  · exact R.toSingle.protected v
  obtain ⟨u,_,rfl⟩:=mem_image.mp K
  exact R.toSingle.protected u

end
end Torus.Duplex.Ridge.Peel
