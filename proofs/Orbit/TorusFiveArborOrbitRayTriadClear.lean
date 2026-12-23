import TorusFiveArborOrbitRayTriadMain
namespace Torus.Duplex.Triad
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}


theorem Game.lift (L:Game (.main e,0,u) (.main e,y,v) k) (U:live u):False:=by
  by_cases V:live v
  · rcases bits (by decide:(0:B)≠1) y with rfl|rfl
    · exact L.lift_pair U V
    exact L.active U V
  exact L.resting U V

theorem Game.main (L:Game (.main e,x,u) (.main e,y,v) k):False:=by
  by_cases I:x=0 ∧ live u
  · rcases I with ⟨rfl,U⟩
    exact L.lift U
  by_cases J:y=0 ∧ live v
  · rcases J with ⟨rfl,V⟩
    exact L.swap.lift V
  exact L.central (e:=e) (by rw [site,ite_eq_right I]) (by rw [site,ite_eq_right J])

theorem Game.clear (L:Game i j k):i.1≠j.1:=by
  rcases i with ⟨t,x,u⟩
  rcases j with ⟨s,y,v⟩
  intro H
  change t=s at H
  subst s
  cases t with
  | solid l=>exact L.solid (l:=l) rfl rfl
  | main e=>exact L.main
  | bar e=>exact L.bar
  | rest e d=>exact L.rest

theorem Game.safe (L:Game i j k):i.1≠j.1 ∧ i.1≠k.1 ∧ j.1≠k.1:=
  ⟨L.clear,L.turn.turn.clear.symm,L.turn.clear⟩

end Torus.Duplex.Triad
