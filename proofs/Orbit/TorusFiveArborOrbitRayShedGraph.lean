import TorusFiveArborOrbitRayShedMono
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


def side (F:Board q a (b+1) t) (i:Fin t) (x y:ZMod 2) (d:ℕ) (s:ZMod 2)
    (u:ZMod q):ZMod 2:=if F.bit d i u=s then y else x

def row (F:Board q a (b+1) t) (i:Fin t) (x y:ZMod 2) (d:ℕ) (s:ZMod 2)
    (u:ZMod q):=F.ordinate (i,side F i x y d s u) u

theorem Fork.tag (R:Fork F x y P i d s) (u:ZMod q):
    F.tag d (i,side F i x y d s u,u)=y-s:=by
  change side F i x y d s u-F.bit d i u=y-s
  unfold side
  split_ifs with h
  · rw [h]
  exact Classical.byContradiction (fun N=>h ((switch x y _ _ R.xy).mp N))

theorem Fork.same (R:Fork F x y P i d s) (u:ZMod q):
    F.E (i,side F i x y d s u,u)=F.E (i,y,0):=by
  unfold side
  split_ifs with h
  · exact Weighted.near R.other R.other (R.toSingle.calm R.toSingle.mem u 0)
  exact Weighted.near R.here R.other (Classical.byContradiction (fun N=>h (R.moved u N)))

theorem Fork.graph (R:Fork F x y P i d s):Arc (Parabola.graph (row F i x y d s)):=by
  intro l hl m hm n hn lm ln mn e
  obtain ⟨u,_,rfl⟩:=mem_image.mp hl
  obtain ⟨v,_,rfl⟩:=mem_image.mp hm
  obtain ⟨w,_,rfl⟩:=mem_image.mp hn
  let W:ZMod q→Ix q t:=fun z=>pos (i,side F i x y d s z) z
  have ne {j k:ZMod q} (g:Parabola.pt (row F i x y d s) j≠Parabola.pt (row F i x y d s) k):
      W j≠W k:=fun z=>g (congrArg _ (Prod.mk.inj (Prod.mk.inj z).2).2)
  have B:3≤(live F y P).card:=by rw [R.high];have :=R.big;omega
  have I:=R.toSingle.mem
  have H:=R.agree.section B R.lt (W u) (W v) (W w) I I I
    ((R.tag u).trans (R.tag v).symm) ((R.tag u).trans (R.tag w).symm)
  apply forbid (ne lm) (ne ln) (ne mn) (Or.inl rfl) H
    ((R.same v).trans (R.same u).symm) ((R.same w).trans (R.same u).symm)
  unfold W
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  exact e

end
end Torus.Duplex.Ridge.Peel
