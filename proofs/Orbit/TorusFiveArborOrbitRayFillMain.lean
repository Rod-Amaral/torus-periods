import TorusFiveArborOrbitRayFillBar
namespace Torus.Duplex.Fill
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}


theorem in_centre (H:area (site i)=some e):
    (i.1=.main e) ∨ (i.1=.bar e ∧ i.2.1=1) ∨ (∃d:Tail q,i.1=.rest e d ∧ i.2.1=1):=by
  rcases i with ⟨t,x,u⟩
  cases t <;> rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
    simp [site,area] at H ⊢ <;> exact H

theorem Game.oddity (L:Game (.main e,0,u) (.main e,y,v) k)
    (U:live u) (V:¬live v) (K:k.2.1=1) (E:shade (tone k)=some 0):False:=by
  have P:shade (tone (.main e,y,v):Tone q c r)=some 1:=by simp [tone,V,shade]
  rcases bits (by decide:(0:B)≠1) y with rfl|rfl
  · exact L.g₃.spin rfl (by change (0:B)≠_;rw [K];decide) P (by simp [tone,U,shade])
  exact L.g₁.spin K.symm (by decide:(1:B)≠0) P E

theorem Game.resting (L:Game (.main e,0,u) (.main e,y,v) k)
    (U:live u) (V:¬live v):False:=by
  have D:u≠v:=fun h=>V (h ▸ U)
  have K:=L.stem e (by simp [area,site]) (by simp [area,site]) D
  rcases k with ⟨t,z,w⟩
  rcases in_centre K with A|⟨A,R⟩|⟨d,A,R⟩
  · change t=.main e at A
    subst t
    by_cases M:z=0 ∧ live w
    · rcases M with ⟨rfl,H⟩
      exact L.turn.turn.lift_pair H U
    exact L.turn.central (e:=e) (by simp [site,V]) (by rw [site,ite_eq_right M])
  · change t=.bar e at A
    subst t
    exact L.oddity U V R (by simp [tone,shade])
  change t=.rest e d at A
  subst t
  exact L.oddity U V R rfl

theorem Game.active (L:Game (.main e,0,u) (.main e,1,v) k)
    (U:live u) (V:live v):False:=by
  rcases k with ⟨t,z,w⟩
  rcases bits (by decide:(0:B)≠1) z with rfl|rfl
  · have H:=L.align e (mark u) 0 (by decide:(0:B)≠1) rfl
      (by simp [tone,U]) (by simp [tone,V])
    obtain ⟨z,Z,C⟩:=H
    rcases from_focus Z with ⟨A,W,_⟩|⟨A,_⟩
    · change t=.main e at A
      change live w at W
      subst t
      exact L.turn.turn.lift_pair W U
    change t=.bar e at A
    subst t
    have Q:fixed q=z:=by simpa [tone] using Z
    subst z
    exact C₀.main_out u U C
  have H:=L.g₃.align e 0 (mark u) (by decide:(1:B)≠0) rfl
    (by simp [tone,V]) (by simp [tone,U])
  obtain ⟨z,Z,Q⟩:=H
  rcases from_focus Z with ⟨A,W,_⟩|⟨A,_⟩
  · change t=.main e at A
    subst t
    exact L.turn.central (e:=e) (by simp [site]) (by simp [site])
  change t=.bar e at A
  subst t
  have E:w=u:=L.turn.turn.match_column (e:=e) (by simp [site]) (by simp [site,U])
  subst w
  have V:colour u=z:=by simpa [tone] using Z
  subst z
  exact C₀.main_in u U Q

end Torus.Duplex.Fill
