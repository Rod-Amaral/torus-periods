import TorusFiveArborOrbitRayPanel

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

variable {m:ℤ} {V:Finset I}


def view (V:Finset I) (f:I→Point) (L:Focal p):=
  V.filter fun i=>offset (projection p f i) L.1=L.2

theorem scan_size (V:Finset I) (f:I→Point) (L:Focal p)
    (e:(V.image (projection p f)).card=V.card):
    (scan (V.image (projection p f)) L).card=(view V f L).card:=by
  simp only [scan,view,filter_image]
  exact card_image_of_injOn ((card_image_iff.mp e).mono (filter_subset _ _))

theorem view_filter (V:Finset I) (f:I→Point) (L:Focal p) (e:I→Prop) [DecidablePred e]:
    view (V.filter e) f L=(view V f L).filter e:=by
  simp only [view,filter_filter,and_comm]

variable (H:Panel q p d V f m)
include H

theorem Panel.scan_tile (x r:Q) (L:Focal p):
    (scan (tile p V f m x r) L).card=(block (view V f L) f m x r).card:=by
  rw [tile,scan_size _ _ _ (H.tiles x r),block,view_filter,block]

theorem Panel.scan_track (x r c:Q) (L:Focal p):
    (scan (track p V f m x r c) L).card=(lane (view V f L) f m x r c).card:=by
  rw [track,scan_size _ _ _ (H.close x r c).2.2.1]
  exact congrArg Finset.card (view_filter _ _ _ _)

theorem Panel.beam_balance (x y r:Q) (L:Focal p):
    (∑ c:Q,(scan (track p V f m x r c) L).card)+q*(scan (tile p V f m y r) L).card=
    (∑ c:Q,(scan (track p V f m y r c) L).card)+q*(scan (tile p V f m x r) L).card:=by
  simp_rw [H.scan_track,H.scan_tile]
  exact probe_balance _ _ _ _ _ _

end
end Torus.OrbitRay
