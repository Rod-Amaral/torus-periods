import TorusFiveArborOrbitRayFillColumn
namespace Torus.Duplex.Fill
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}


theorem tone_rest {d:Tail q} (H:tone i=.rest e d):i.1=.rest e d:=by
  rcases i with ⟨t,x,u⟩
  cases t <;> simp [tone] at H ⊢
  · split at H <;> contradiction
  exact H

theorem Game.rigid {d:Tail q} (L:Game (.rest e d,x,u) (.rest e d,y,v) k)
    (X:x=y):False:=by
  subst y
  rcases bits (by decide:(0:B)≠1) x with rfl|rfl
  · exact L.no_out (s:=.rest e d) rfl rfl
  exact L.no_rest (e:=e) (d:=d) (by simp [site]) (by simp [site])

theorem Game.rest {d:Tail q} (L:Game (.rest e d,x,u) (.rest e d,y,v) k):False:=by
  by_cases X:x=y
  · exact L.rigid X
  have K:=tone_rest (L.mono X rfl).symm
  rcases k with ⟨t,z,w⟩
  change t=.rest e d at K
  subst t
  rcases bits X z with E|E
  · exact L.turn.turn.rigid E
  exact L.turn.rigid E.symm

theorem from_focus {s:C q} (H:tone i=.focus e s):
    (i.1=.main e ∧ live i.2.2 ∧ s=(if i.2.1=0 then mark i.2.2 else 0)) ∨
    (i.1=.bar e ∧ s=(if i.2.1=0 then fixed q else colour i.2.2)):=by
  rcases i with ⟨t,x,u⟩
  cases t <;> simp [tone] at H ⊢
  · split at H
    · obtain ⟨P,Q⟩:=Tone.focus.inj H
      exact ⟨P,by assumption,Q.symm⟩
    contradiction
  exact ⟨H.1,H.2.symm⟩

theorem Game.bar_mix (L:Game (.bar e,0,u) (.bar e,1,v) k):False:=by
  rcases k with ⟨t,z,w⟩
  rcases bits (by decide:(0:B)≠1) z with rfl|rfl
  · have H:=L.align e (fixed q) (colour v) (by decide:(0:B)≠1) rfl
      (by simp [tone]) (by simp [tone])
    obtain ⟨z,Z,C⟩:=H
    rcases from_focus Z with ⟨A,U,_⟩|⟨A,_⟩
    · change t=.main e at A
      change live w at U
      subst t
      have W:v=w:=L.turn.match_column (e:=e) (by simp [site]) (by simp [site,U])
      subst v
      have Q:mark w=z:=by simpa [tone,U] using Z
      subst z
      exact C₀.bar_out w U C
    change t=.bar e at A
    subst t
    exact L.turn.turn.no_out (s:=.bar e) rfl rfl
  have H:=L.g₃.align e (colour v) (fixed q) (by decide:(1:B)≠0) rfl
    (by simp [tone]) (by simp [tone])
  obtain ⟨z,Z,Q⟩:=H
  rcases from_focus Z with ⟨A,U,_⟩|⟨A,_⟩
  · change t=.main e at A
    change live w at U
    subst t
    have V:v=w:=by
      by_contra D
      have J:=L.g₁.stem e (by simp [area,site]) (by simp [area,site]) D
      simp [area,site] at J
    subst v
    have W:(0:C q)=z:=by simpa [tone,U] using Z
    subst z
    exact C₀.bar_in w U Q
  change t=.bar e at A
  subst t
  exact L.turn.bar_pair

theorem Game.bar (L:Game (.bar e,x,u) (.bar e,y,v) k):False:=by
  rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
    rcases bits (by decide:(0:B)≠1) y with rfl|rfl
  · exact L.no_out (s:=.bar e) rfl rfl
  · exact L.bar_mix
  · exact L.swap.bar_mix
  exact L.bar_pair

end Torus.Duplex.Fill
