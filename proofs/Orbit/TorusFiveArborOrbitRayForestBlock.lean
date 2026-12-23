import TorusFiveArborOrbitRayForestColor
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

def span (r:ℕ):ℕ:=4*(r+17)

def period (r:ℕ):ℕ:=steps (r*span r+1)+1

def Ready (r m:ℕ):Prop:=1≤r ∧ period r+8≤m

theorem Ready.span_le (W:Ready r m):r*span r+2≤m:=by
  have E:=W.2
  unfold period steps at E
  have L:=Nat.le_mul_of_pos_right (r*span r+1) (show 0<2^(4*(r*span r+1+1)) by positivity)
  omega

theorem Ready.rate (W:Ready r m):Rate (r*(span r*m)) (r*span r) m (span r):=by
  have U:2≤r*span r:=by
    have :=W.1
    unfold span
    nlinarith
  have V:=W.2
  unfold period at V
  have B:=W.span_le
  have L:=Nat.mul_le_mul_right m U
  rw [←mul_assoc]
  exact ⟨by omega,by omega,by rw [mul_comm],by unfold span;omega⟩

theorem Ready.color [Fintype α] [DecidableEq α] (W:Ready r m)
    {G:Route α (r*(span r*m))} (X:Clean G (period r)) (Q:Fintype.card α<2^(17*(span r*m))):
    ∃p:α → Fin (2*(span r*m)),Dusk.Proper (graph G) univ p:=by
  have M:0<m:=by have :=W.2;omega
  have S:0<span r:=by unfold span;omega
  have R:0<r:=W.1
  let _ : NeZero (r*(span r*m)):=⟨by positivity⟩
  apply W.rate.color (r:=(r+17)*m) X Q
  · exact le_of_eq (by ring)
  unfold span
  nlinarith only [M,Nat.zero_le (r*m)]

end
end Torus.Duplex.Forest
