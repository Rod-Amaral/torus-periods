import TorusFiveArborOrbitRayPackSite
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}


theorem focus_view (x:B) (i:Node q c r s) (j:Fin c) (D:C q):
    Fill.tone (view x i)=.focus j D ↔ tone i=.focus (j,x) D:=by
  rcases i with ⟨t,z,w⟩
  cases t with
  | solid l | free l=>simp [view,send,Fill.tone,tone]
  | main e | bar e=>
    rcases e with ⟨f,y⟩
    rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
      rcases bits (by decide:(0:B)≠1) y with rfl|rfl <;>
        rcases bits (by decide:(0:B)≠1) z with rfl|rfl <;>
          by_cases H:live w <;> simp [view,send,turn,Fill.tone,tone,H]
  | rest e d=>simp [view,send,Fill.tone,tone]

theorem calm_view (x:B) (i:Node q c r s) (j:Fin c) (D:Quiet q):
    Fill.tone (view x i)=.calm j D ↔ tone i=.calm (j,x) D:=by
  rcases i with ⟨t,z,w⟩
  cases t with
  | solid l | free l=>simp [view,send,Fill.tone,tone]
  | main e=>
    rcases e with ⟨f,y⟩
    rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
      rcases bits (by decide:(0:B)≠1) y with rfl|rfl <;>
        by_cases H:live w <;> simp [view,send,Fill.tone,tone,H]
  | bar e=>by_cases H:x=e.2 <;> simp [view,send,Fill.tone,tone,H]
  | rest e d=>simp [view,send,Fill.tone,tone]

theorem shade_view (x:B) (i:Node q c r s) (y:B)
    (H:Fill.shade (Fill.tone (view x i))=some y):shade (tone i)=some y:=by
  rcases i with ⟨t,z,w⟩
  cases t with
  | solid l | free l=>simp [view,send,Fill.tone,Fill.shade] at H
  | main e=>
    by_cases U:x=e.2 <;> by_cases V:live w <;>
      simp [view,send,Fill.tone,Fill.shade,tone,shade,U,V] at H ⊢ <;> exact H
  | bar e=>
    by_cases U:x=e.2 <;>
      simp [view,send,Fill.tone,Fill.shade,tone,shade,U] at H ⊢ <;> exact H
  | rest e d=>exact H

end Torus.Duplex.Pack
