import TorusFiveArborOrbitRayDuetView
namespace Torus.Duplex.Doubled
open Digits Ovals Mix Finset
open Loom (Scheme B Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}


theorem inward (x:B) (i:Node q c r s) (j:Fin c) (D:ZMod q):
    Loom.site (view x i)=.inside j D ↔ site i=.inside (j,x) D:=by
  rcases i with ⟨t,z,w⟩
  have P:flip 0=1:=by decide
  have Q:flip 1=0:=by decide
  cases t with
  | solid l=>simp [view,send,Loom.site,site]
  | free l=>simp [view,send,Loom.site,site]
  | main e | bar e=>
    rcases e with ⟨f,y⟩
    rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
      rcases bits (by decide:(0:B)≠1) y with rfl|rfl <;>
        rcases bits (by decide:(0:B)≠1) z with rfl|rfl <;>
          simp [view,send,turn,Loom.site,site,P,Q,Loom.high,anchor]
  | rest e d=>
    rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
      rcases bits (by decide:(0:B)≠1) z with rfl|rfl <;>
        simp [view,send,turn,Loom.site,site,P,Q,Loom.high]

theorem outward (x:B) (i:Node q c r s) (j:Fin c):
    Loom.site (view x i)=.outside (.bar j) ↔ site i=.inside (j,flip x) (-1):=by
  rcases i with ⟨t,z,w⟩
  have P:flip 0=1:=by decide
  have Q:flip 1=0:=by decide
  have R:=Loom.sign_ne C₀.odd
  cases t with
  | solid l=>simp [view,send,Loom.site,site]
  | free l=>simp [view,send,Loom.site,site]
  | main e=>
    by_cases V:live w <;> by_cases U:z=e.2 <;> by_cases J:x=e.2 <;>
      simp [view,send,turn,Loom.site,site,U,V,J,R]
  | bar e=>
    rcases e with ⟨f,y⟩
    rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
      rcases bits (by decide:(0:B)≠1) y with rfl|rfl <;>
        rcases bits (by decide:(0:B)≠1) z with rfl|rfl <;>
          simp [view,send,turn,Loom.site,site,P,Q,R]
  | rest e d=>
    rcases bits (by decide:(0:B)≠1) x with rfl|rfl <;>
      rcases bits (by decide:(0:B)≠1) z with rfl|rfl <;>
        simp [view,send,turn,Loom.site,site,P,Q,d.property.2.2]

theorem area_view (x:B) (i:Node q c r s) (j:Fin c):
    Loom.area (Loom.site (view x i))=some j ↔ area (site i)=some (j,x):=by
  have E: Loom.area (Loom.site (view x i))=some j ↔
      ∃d:ZMod q,Loom.site (view x i)=.inside j d:=by
    cases Loom.site (view x i) <;> simp [Loom.area]
  rw [E]
  simp_rw [inward]
  cases site i <;> simp [area]

end Torus.Duplex.Doubled
