import TorusFiveArborOrbitRayTriadEdge
namespace Torus.Duplex.Triad
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}


theorem Game.edge (L:Game i j k) (I:site i=.inside e 1) (J:site j=.inside e 1)
    (K:site k=.inside e 1):False:=by
  rcases i with ⟨t,x,u⟩
  rcases j with ⟨s,y,v⟩
  rcases k with ⟨r,z,w⟩
  have P:=edge_at I
  have Q:=edge_at J
  have R:=edge_at K
  dsimp only at P Q R
  rcases P with ⟨rfl,rfl,U⟩|⟨rfl,rfl⟩ <;>
    rcases Q with ⟨rfl,rfl,V⟩|⟨rfl,rfl⟩ <;>
      rcases R with ⟨rfl,rfl,W⟩|⟨rfl,rfl⟩
  all_goals first
    | exact L.lift_pair U V
    | exact L.bar_pair
    | exact L.turn.lift_pair V W
    | exact L.turn.bar_pair
    | exact L.turn.turn.lift_pair W U
    | exact L.turn.turn.bar_pair

theorem Game.no_out (L:Game i j k) {s:Out q c r} (I:site i=.outside s) (J:site j=.outside s):
    False:=by
  cases s with
  | solid l=>exact L.solid I J
  | bar e=>exact L.unique _ I J (.bar e) 0 (fun _ H=>outside_at H) (fun _=>rfl)
  | rest e d=>exact L.unique _ I J (.rest e d) 0 (fun _ H=>outside_rest H) (fun _=>rfl)

theorem Game.no_rest (L:Game i j k) {d:Tail q} (I:site i=.inside e (high d))
    (J:site j=.inside e (high d)):False:=
  L.unique _ I J (.rest e d) 1 (fun _ H=>inside_rest H) (fun _=>rfl)

theorem Game.match_column (L:Game i j k) (I:site i=.inside e 1) (J:site j=.inside e 1):
    i.2.2=j.2.2:=by
  by_contra D
  exact L.edge I J ((L.slot (I.trans J.symm) D).symm.trans I)

end Torus.Duplex.Triad
