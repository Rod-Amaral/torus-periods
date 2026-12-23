import TorusFiveArborOrbitRayGoldPlane
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable (f:Frame q)

noncomputable def Frame.tip (f:Frame q) (u:F):F:=f.row (Function.invFun f.col u)

theorem Frame.tip_col (i:I):f.tip (f.col i)=f.row i:=by
  unfold Frame.tip
  rw [Function.leftInverse_invFun f.distinct_col]

@[instance_reducible] noncomputable def Frame.scheme (f:Frame q):Triad.Scheme q where
  odd:=by have :=f.residue;omega
  hot:=univ.image f.col
  tip:=f.tip
  colour:=fun x=>f.hue (some x)
  valid:=fun _ =>palette _
  one:=by
    intro x h
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    rw [←f.top]
    exact f.start i
  avoid:=by
    intro x hx y hy d v
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    rw [f.tip_col,f.tip_col]
    exact f.barrier (fun e=>d (congrArg f.col e)) v
  cap:=by
    intro x hx y hy d z hz e g
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    obtain ⟨k,_,rfl⟩:=mem_image.mp hz
    rw [f.tip_col,f.tip_col,f.tip_col]
    exact f.cap (fun l=>d (congrArg f.col l)) (fun l=>e (congrArg f.col l))
      (fun l=>g (congrArg f.col l))
  chord:=by
    intro x hx v w d h
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    rw [f.tip_col] at h
    exact f.chord i v w d h

theorem Frame.six:f.scheme.hot.card=6:=by
  change (univ.image f.col).card=6
  rw [card_image_of_injective _ f.distinct_col]
  simp [I]

theorem six (R:q%60=59):∃S:Triad.Scheme q,S.hot.card=6:=by
  obtain ⟨f⟩:=frame R
  exact ⟨f.scheme,f.six⟩

end Torus.Duplex.Gold
