import TorusFiveArborOrbitRayTwistGuard
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

variable {u v w:F} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node c r}


theorem low_inj (U:¬live u) (V:¬live v) (E:low u U=low v V):u=v:=by
  have H:=congrArg Fin.val E
  unfold live at U V
  simp only [low] at H
  apply Fin.ext
  omega

theorem not_low (d:Tail):high d≠0 ∧ high d≠1:=by revert d;decide +kernel

theorem high_inj {d f:Tail} (H:high d=high f):d=f:=by revert d f;decide +kernel

theorem tag_solid (H:tone i=.solid l u):
    i.1=.solid l ∧ i.2.2=u:=by
  rcases i with ⟨t,x,v⟩
  cases t <;> simp [tone] at H ⊢
  · exact H
  split at H <;> contradiction

theorem tag_calm (U:¬live u) (H:tone i=.calm e (low u U)):
    i.1=.main e ∧ i.2.2=u:=by
  rcases i with ⟨t,x,v⟩
  cases t <;> simp [tone] at H ⊢
  split at H
  · contradiction
  rename_i V
  exact ⟨(Tone.calm.inj H).1,low_inj V U (Tone.calm.inj H).2⟩

theorem bits (n:x≠y) (z:B):z=x ∨ z=y:=by revert x y z;decide +kernel

theorem Game.rare (L:Game i j k) (U:i.1=j.1) (V:i.2.2=j.2.2)
    (H:tone i=tone j) (G:∀k:Node c r,tone k=tone i → k.1=i.1 ∧ k.2.2=i.2.2):False:=by
  have ne:i.2.1≠j.2.1:=fun e=>L.ne (Prod.ext U (Prod.ext e V))
  obtain ⟨A,B⟩:=G k (L.mono ne H).symm
  rcases bits ne k.2.1 with h|h
  · exact L.g₂.ne (Prod.ext A (Prod.ext h B))
  exact L.g₅.ne (Prod.ext (A.trans U) (Prod.ext h (B.trans V)))

theorem Game.single (L:Game (.solid l,x,u) (.solid l,y,u) k):False :=
  L.rare rfl rfl rfl (fun _ H=>tag_solid H)

theorem Game.paired (L:Game (.main e,x,u) (.main e,y,u) k) (U:¬live u):False:=by
  apply L.rare rfl rfl rfl
  intro i H
  rw [tone,dite_eq_right U] at H
  exact tag_calm U H

end Torus.Duplex.Twist
