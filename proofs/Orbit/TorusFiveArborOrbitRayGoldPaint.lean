import TorusFiveArborOrbitRayGoldOrbit
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

open Ridge.Rivulet
variable (f:Frame q)

noncomputable def Frame.locate (f:Frame q) (x:Pt q):J:=Classical.choose (f.represent x)

theorem Frame.located (x:Pt q):f.apply (f.locate x) (f.base x)=x:=
  Classical.choose_spec (f.represent x)

theorem Frame.zero:f.locate none=0:=by
  apply f.distinct (f.base none)
  change f.apply (f.locate none) (f.base none)=f.apply 0 (f.base none)
  rw [f.located,f.unit,f.base_none]

theorem Frame.next (i:I) (x:Pt q):f.locate (f.apply (generator i) x)=step i (f.locate x):=by
  apply f.distinct (f.base x)
  change f.apply (f.locate (f.apply (generator i) x)) (f.base x)=
    f.apply (step i (f.locate x)) (f.base x)
  have L:=f.located (f.apply (generator i) x)
  rw [f.base_near] at L
  rw [L,←f.generate,f.located]

noncomputable def Frame.hue (f:Frame q) (x:Pt q):Triad.C:=tint (f.locate x)

theorem Frame.start (i:I):f.hue (f.apply (generator i) none)=1:=by
  rw [Frame.hue,f.next,f.zero,first_edge]
  exact Gold.start i

theorem Frame.edge (i:I) (x:Pt q):f.hue x≠f.hue (f.apply (generator i) x):=by
  rw [Frame.hue,Frame.hue,f.next]
  exact paint _ _

end Torus.Duplex.Gold
