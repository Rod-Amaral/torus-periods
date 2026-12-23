import TorusFiveInkView
namespace Torus.Mirror.Spin.Ink
open Finset
variable {p a b i j k s t x v:ℕ}

variable [Fact p.Prime] {f g:ZMod p→ZMod p}
local notation "F" => ZMod p

theorem View.active (V:View f g a b) (t:ℕ) :
    live p a b t=true ↔ t<p ∧ V.atX t∈regular f g := by
  simp only [live,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,mem_regular,
    atX,V.first,V.second,ne_eq,add_left_inj,mul_right_inj' V.na]
  have E:(↑(t*t):F) = ↑(a*t*t+b*t) ↔ (t*t)%p=(a*t*t+b*t)%p :=
    ZMod.natCast_eq_natCast_iff _ _ _
  push_cast at E
  rw [←E]
  simp [sq,mul_assoc]

theorem View.diff (V:View f g a b) (h:live p a b t=true) (l:live p a b x=true)
    (n:t≠x) : V.atX t≠V.atX x := by
  intro E
  have C:=congrArg ZMod.val (V.inj E)
  rw [ZMod.val_natCast_of_lt ((V.active _).mp h).1,
    ZMod.val_natCast_of_lt ((V.active _).mp l).1] at C
  exact n C

theorem View.leftLine (V:View f g a b) (e:Left p a b t x v) :
    det (V.atX t,f (V.atX t)) (V.atX x,f (V.atX x)) (V.atX v,g (V.atX v))=0 := by
  have H := (ZMod.natCast_eq_natCast_iff (t*x+a*v*v+b*v) ((t+x)*v) p).mpr e
  push_cast at H
  simp only [det,atX,V.first,V.second]
  linear_combination V.l*V.A*((x:F)-t)*H

theorem View.rightLine (V:View f g a b) (e:Right p a b t x v) :
    det (V.atX t,g (V.atX t)) (V.atX x,g (V.atX x)) (V.atX v,f (V.atX v))=0 := by
  have H := (ZMod.natCast_eq_natCast_iff (a*t*x+v*v) ((a*(t+x)+b)*v) p).mpr e
  push_cast at H
  simp only [det,atX,V.first,V.second]
  linear_combination V.l*V.A*((x:F)-t)*H

theorem View.constant (V:View f g a b) (mono:Mono p a b)
    {A B:ZMod p→Fin 2} (l:ClosedColors f g A B) (r:ClosedColors g f B A) :
    ∃ c:Fin 2,∀ t∈regular f g,A t=c ∧ B t=c := by
  let L (n:ℕ) := A (V.atX n)
  let R (n:ℕ) := B (V.atX n)
  have h (u:ℕ) (g:live p a b u=true):= ((V.active _).mp g).2
  have H:Law p a b Left L R := by
    intro t x v ht hx hv tx e w
    exact l _ (h _ ht) _ (h _ hx) (V.diff ht hx tx) w _ (h _ hv) (V.leftLine e)
  have G:Law p a b Right R L := by
    intro t x v ht hx hv tx e w
    unfold ClosedColors at r
    rw [symm_regular] at r
    exact r _ (h _ ht) _ (h _ hx) (V.diff ht hx tx) w _ (h _ hv) (V.rightLine e)
  obtain ⟨c,w⟩:=agree mono H G
  refine ⟨c,fun t ht=>?_⟩
  obtain ⟨u,rfl⟩:=V.onto t
  have W:=w u.val ((V.active _).mpr ⟨u.val_lt,by rwa [ZMod.natCast_zmod_val]⟩)
  simpa only [L,R,ZMod.natCast_zmod_val] using W

#print axioms View.constant

end Torus.Mirror.Spin.Ink
