import TorusFiveInkCheck
namespace Torus.Mirror.Spin.Ink
open Finset
variable {p a b i j k s t x v:ℕ}

local notation "K" => ZMod 13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def up (t:K) := t^2
def down (t:K) := -t^2
def red (t:K) : Fin 2 := if t^6=1 then 1 else 0
def blue (t:K) : Fin 2 := 1-red t

theorem arc13 (f:K→K) (h:∀ x y z:K,x≠y→x≠z→y≠z→
    det (x,f x) (y,f y) (z,f z)≠0) : Arc (Parabola.graph f) := by
  intro i hi j hj k hk ij ik jk
  obtain ⟨x,_,rfl⟩:=mem_image.mp hi
  obtain ⟨y,_,rfl⟩:=mem_image.mp hj
  obtain ⟨z,_,rfl⟩:=mem_image.mp hk
  exact h x y z (fun e=>ij (congrArg _ e)) (fun e=>ik (congrArg _ e)) (fun e=>jk (congrArg _ e))

theorem closed13 (f g:K→K) (A B:K→Fin 2)
    (h:∀ x y z:K,x≠y→f x≠g x→f y≠g y→f z≠g z→
      det (x,f x) (y,f y) (z,g z)=0→ A x=A y→B z=A x) : ClosedColors f g A B :=
  fun x hx y hy n e z hz H=>h x y z n (mem_regular.mp hx) (mem_regular.mp hy)
    (mem_regular.mp hz) H e

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
theorem fails13 : ¬Duo.Sufficient 2 13 := by
  intro ok
  have U:=arc13 up (by decide +kernel)
  have D:=arc13 down (by decide +kernel)
  have W:up 1≠down 1:=by decide +kernel
  have n:up≠down:=fun e=>W (congrFun e _)
  have l:=closed13 up down red blue (by decide +kernel)
  have r:=closed13 down up blue red (by decide +kernel)
  obtain ⟨i,w⟩:=ok.colors U D n l r
  have h:=w 1 (mem_regular.mpr W)
  exact (by decide +kernel : red 1≠blue 1) (h.1.trans h.2.symm)

#print axioms fails13

end Torus.Mirror.Spin.Ink
