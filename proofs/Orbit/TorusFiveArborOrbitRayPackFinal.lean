import TorusFiveArborOrbitRayPackFixed
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}


theorem Game.free {l:Fin s} (L:Game (.free l,x,u) (.free l,y,v) k):False:=by
  apply L.ordinary (fun _ _=>rfl) _ (fun _ _ _=>rfl) (fun _ _ _ _=>rfl)
  · rintro ⟨t,z,w⟩ H
    cases t <;> simp [tone] at H ⊢
    · exact H
    split at H <;> contradiction
  rintro ⟨t,z,w⟩ a b H
  cases t <;> simp [site] at H ⊢
  exact H

theorem Game.rest {h:Fin c} {d:Trunk q}
    (L:Game (.rest h d,x,u) (.rest h d,y,v) k):False:=by
  apply L.ordinary (fun _ _=>rfl) _ (fun _ _ _=>rfl) (fun _ _ _ _=>rfl)
  · rintro ⟨t,z,w⟩ H
    cases t <;> simp [tone] at H ⊢
    · split at H <;> contradiction
    exact H
  rintro ⟨t,z,w⟩ a b H
  cases t <;> simp [site] at H ⊢
  · split at H <;> simp [Ne.symm d.property.1,Ne.symm d.property.2.1] at H
  · split at H <;> simp [Ne.symm d.property.2.1,Ne.symm d.property.2.2] at H
  have P:∀x y:B,flip x=flip y → x=y:=by decide +kernel
  exact ⟨⟨H.1.1,Subtype.ext H.2⟩,P _ _ H.1.2⟩

theorem Game.clear (L:Game i j k):i.1≠j.1:=by
  rcases i with ⟨t,x,u⟩
  rcases j with ⟨w,y,v⟩
  intro H
  change t=w at H
  subst w
  cases t with
  | solid l=>exact L.solid
  | free l=>exact L.free
  | main e=>exact L.owned (x:=e.2) ⟨e.1,.inl rfl⟩ ⟨e.1,.inl rfl⟩ rfl
  | bar e=>exact L.owned (x:=e.2) ⟨e.1,.inr rfl⟩ ⟨e.1,.inr rfl⟩ rfl
  | rest e d=>exact L.rest

theorem Game.safe (L:Game i j k):i.1≠j.1 ∧ i.1≠k.1 ∧ j.1≠k.1:=
  ⟨L.clear,L.turn.turn.clear.symm,L.turn.clear⟩

end Torus.Duplex.Pack
