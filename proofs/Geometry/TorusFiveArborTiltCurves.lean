import TorusFiveArborTiltQuad
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
variable {α:Type} {h:Finset ι→α} {u v:ℤ→ℤ}

open Law
variable [Fact p.Prime] {X Y:ι→ZMod p} {W:Finset ι}
local notation "F" => ZMod p

def Curves (m:ℕ) (f:ι→Point) (V:Finset ι) (X Y:ι→F):Prop:=
  ∀t c:ℤ,let W:=pick m (fun y=>t*y+c) f V
         W.Nonempty → Parabolic X Y W

theorem Curves.frames (C:Curves m f V X Y):Complete m f V X:=
  fun t c H=>(C t c H).1

theorem Curves.code (C:Curves m f V X Y):Straight m f (packet X Y) V (quadratics p):=by
  intro t c
  rcases (pick m (fun y=>t*y+c) f V).eq_empty_or_nonempty with e|e
  · rw [response,e,sum_empty]
    exact (quadratics p).zero_mem
  exact (C t c e).inCode

theorem Curves.column (hm:0<m) (big:5≤p) (co:m.Coprime p)
    (C:Curves m f V X Y) (U:Local m u) (N:(pick m u f V).Nonempty):
    ∃x:ℤ,(pick m (fun _=>x) f V).Nonempty ∧
      recordAt X Y (pick m u f V)=recordAt X Y (pick m (fun _=>x) f V):=
  C.frames.decode hm C.code (cancelQuad co) (interpolate big) U N

theorem Curves.every (hm:0<m) (big:5≤p) (co:m.Coprime p)
    (C:Curves m f V X Y) (U:Local m u) (N:(pick m u f V).Nonempty):
    Parabolic X Y (pick m u f V):=by
  obtain ⟨x,A,B⟩:=C.column hm big co U N
  have E:Parabolic X Y (pick m (fun _=>x) f V):=by
    simpa only [zero_mul,zero_add] using C 0 x (by simpa only [zero_mul,zero_add] using A)
  obtain ⟨a,b,c,ne,L⟩:=E.2
  have J:=C.frames.every hm U N
  refine ⟨J,a,b,c,ne,fun i hi=>?_⟩
  obtain ⟨j,hj,R⟩:=E.1.onto (X i)
  rw [←J.value hi Y,B,←R,E.1.value hj Y]
  exact L j hj

#print axioms Curves.column
#print axioms Curves.every

end Rigid

end Torus.Projection
