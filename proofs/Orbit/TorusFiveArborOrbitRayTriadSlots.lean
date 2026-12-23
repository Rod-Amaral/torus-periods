import TorusFiveArborOrbitRayTriadBasic
namespace Torus.Duplex.Triad
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}


theorem fixed_at (H:site i=.outside (.solid l)):
    i.1=.solid l:=by
  rcases i with ⟨t,x,u⟩
  cases t <;> simp [site] at H ⊢
  · exact H
  all_goals split at H <;> simp at H

theorem central_at (H:site i=.inside e 0):
    i.1=.main e ∧ ¬(i.2.1=0 ∧ live i.2.2):=by
  rcases i with ⟨t,x,u⟩
  cases t <;> simp [site] at H ⊢
  · obtain ⟨A,B⟩:=H
    exact ⟨A,B⟩
  · split at H <;> simp at H
  rename_i h d
  split at H <;> simp [(not_low d).1] at H

theorem outside_at (H:site i=.outside (.bar e)):
    i.1=.bar e ∧ i.2.1=0:=by
  rcases i with ⟨t,x,u⟩
  cases t <;> simp [site] at H ⊢
  · split at H <;> simp_all
  split at H <;> simp at H

theorem edge_at (H:site i=.inside e 1):
    (i.1=.main e ∧ i.2.1=0 ∧ live i.2.2) ∨ (i.1=.bar e ∧ i.2.1=1):=by
  rcases i with ⟨t,x,u⟩
  cases t <;> simp [site] at H ⊢
  · obtain ⟨A,B⟩:=H
    exact ⟨A,B⟩
  · split at H
    · contradiction
    exact ⟨(Site.inside.inj H).1,(bits (by decide:(0:B)≠1) x).resolve_left (by assumption)⟩
  rename_i h d
  split at H <;> simp [(not_low d).2] at H

theorem outside_rest {d:Tail q} (H:site i=.outside (.rest e d)):
    i.1=.rest e d ∧ i.2.1=0:=by
  rcases i with ⟨t,x,u⟩
  cases t <;> simp [site] at H ⊢
  · split at H <;> simp at H
  split at H <;> simp_all

theorem inside_rest {d:Tail q} (H:site i=.inside e (high d)):
    i.1=.rest e d ∧ i.2.1=1:=by
  rcases i with ⟨t,x,u⟩
  cases t <;> simp [site] at H ⊢
  · split at H <;> simp [(not_low d).1.symm,(not_low d).2.symm] at H
  · split at H <;> simp [(not_low d).2.symm] at H
  rename_i h f
  split at H
  · contradiction
  exact ⟨⟨(Site.inside.inj H).1,high_inj (Site.inside.inj H).2⟩,(bits (by decide:(0:B)≠1) x).resolve_left (by assumption)⟩

end Torus.Duplex.Triad
