import TorusFiveArborOrbitRayPackConvertGold
namespace Torus.Duplex.Gold
open Digits Ovals Mix Finset
open scoped Classical
variable {q d:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

open Ridge.Rivulet
variable (f:Frame q)

theorem Frame.base_chosen (j:J):f.base (f.apply j none)=none:=by
  have E:f.orbit (f.apply j none)=f.orbit none:=f.equal ⟨j,rfl⟩
  have H:none∈f.orbit (f.apply j none):=by rw [E];exact f.member none
  unfold Frame.base chief
  rw [ite_eq_left H]

theorem Frame.hue_at (j:J):f.hue (f.apply j none)=tint j:=by
  apply congrArg tint
  apply f.distinct none
  have L:=f.located (f.apply j none)
  rwa [f.base_chosen] at L

theorem Frame.third:∃m:F,f.scheme.colour m=2:=by
  have X:=f.hue_at 5
  rw [show tint 5=2 by decide +kernel] at X
  cases E:f.apply 5 none with
  | none=>exact (f.free (j:=5) (by decide) none E).elim
  | some m=>
    rw [E] at X
    exact ⟨m,X⟩

theorem seven (R:q%60=59):
    ∃S:Fill.Scheme q,S.hot.card=7 ∧ S.size=2:=by
  obtain ⟨f⟩:=frame R
  obtain ⟨m,M⟩:=f.third
  refine ⟨(Fill.lift f.scheme m M).scheme,?_,rfl⟩
  rw [Fill.Plan.count]
  change f.scheme.hot.card+({m}:Finset F).card=7
  rw [f.six,card_singleton]

end Torus.Duplex.Gold
