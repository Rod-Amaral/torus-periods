import TorusFiveArborOrbitRayPackConvert
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}


theorem tone_solid (H:tone i=.solid l u):
    i.1=.solid l ∧ i.2.2=u:=by
  rcases i with ⟨t,x,v⟩
  cases t <;> simp [tone] at H ⊢
  · exact H
  split at H <;> contradiction

theorem site_solid (H:site i=.outside (.solid l)):
    i.1=.solid l:=by
  rcases i with ⟨t,x,u⟩
  cases t <;> simp [site] at H ⊢
  exact H

theorem Game.solid (L:Game (.solid l,x,u) (.solid l,y,v) k):False:=by
  by_cases U:u=v
  · subst v
    have X:x≠y:=fun h=>L.ne (by rw [h])
    have H:=L.mono X rfl
    obtain ⟨A,B⟩:=tone_solid (i:=k) (u:=u) (l:=l) H.symm
    rcases bits X k.2.1 with K|K
    · exact L.g₂.ne (Prod.ext A (Prod.ext K B))
    exact L.g₅.ne (Prod.ext A (Prod.ext K B))
  have A:k.1=.solid l:=site_solid (L.slot rfl U).symm
  rcases k with ⟨t,z,w⟩
  change t=.solid l at A
  subst t
  rcases L.stay rfl U rfl rfl rfl with H|H
  · change w=u at H
    subst w
    have X:x≠z:=fun h=>L.g₄.ne (by rw [h])
    have H:=L.g₄.mono X rfl
    exact U (Tone.solid.inj H).2
  change w=v at H
  subst w
  have Y:y≠z:=fun h=>L.g₁.ne (by rw [h])
  have H:=L.g₁.mono Y rfl
  exact U (Tone.solid.inj H).2.symm

theorem Game.ordinary {t:Tag q c r s} (L:Game (t,x,u) (t,y,v) k)
    (Q:∀w:ZMod q,∀x:B,value (t,x,w)=w^2)
    (slot:∀i:Node q c r s,∀x:B,∀u:ZMod q,site i=site (t,x,u) → i.1=t ∧ i.2.1=x)
    (same:∀x:B,∀u v:ZMod q,site (t,x,u)=site (t,x,v))
    (key:∀x y:B,∀u v:ZMod q,tone (t,x,u)=tone (t,y,v))
    (colour:∀i:Node q c r s,tone i=tone (t,x,u) → i.1=t):False:=by
  have single {i j k:Node q c r s} (G:Game i j k) (I:i.1=t) (J:j.1=t)
      (D:i.2.1=j.2.1):False:=by
    rcases i with ⟨l₁,x,u⟩
    rcases j with ⟨l₂,y,v⟩
    dsimp only at I J D
    subst l₁ l₂ y
    have E:u≠v:=fun h=>G.ne (by rw [h])
    have X:=G.slot (same _ _ _) E
    obtain ⟨A,B⟩:=slot k _ _ X.symm
    rcases k with ⟨l,z,w⟩
    change l=t at A
    change z=x at B
    subst l z
    rcases G.stay (same _ _ _) E (Q _ _) (Q _ _) (Q _ _) with H|H
    · exact G.g₂.ne (Prod.ext rfl (Prod.ext rfl H))
    exact G.g₅.ne (Prod.ext rfl (Prod.ext rfl H))
  by_cases E:x=y
  · exact single L rfl rfl E
  have H:=colour k (L.mono E (key _ _ _ _)).symm
  rcases bits E k.2.1 with A|A
  · exact single L.turn.turn H rfl A
  exact single L.turn rfl H A.symm

end Torus.Duplex.Pack
