import TorusFiveArborBellCover
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Bell
open Genuine

def One (m:ℕ) (g:Play m→ℤ):Prop:=
  ∃(ι:Type) (V:Finset ι) (f:ι→Point),∀u,g u=∑i∈V,hit u (f i)

theorem basic (m:ℕ) (A:Point):One m (fun u=>hit u A):=
  ⟨Unit,{()},fun _=>A,fun _=>by simp⟩

theorem unary {G:Play m→ℤ} (hm:0<m) (H:Made 1 m (fun _ x=>G x)):One m G:=by
  obtain ⟨α,S,f,_,T⟩:=row_supply (D:=fun (_:Play 1) x=>G x) (u:=fixed 1 0) hm H
  exact ⟨α,S,f,T⟩

theorem complement (hp:p.Prime) (A:Point):One p (fun u=>1-hit u A):=by
  have K:Span 1 p (fun _ u=>1-hit u A):=
    (all_one (by decide:0<1) hp.pos).span.sub (all_left (by decide) A).span
  have L:Positive (fun u:Play p=>fun _:Play 1=>1-hit u A):=by
    intro u _
    have:=bit u A
    dsimp;omega
  apply unary hp.pos
  have B':∀{F:Play (p^1)→Play 1→ℤ},Span (p^1) 1 F → Positive F → Made (p^1) 1 F:=
    fun H P=>single_factor hp H P
  rw [pow_one] at B'
  exact (B' K.swap L).swap

theorem times {G:Play m→ℤ} {F:Play n→ℤ} (A:One m G) (B:One n F):
    Made m n (fun u v=>G u*F v):=by
  obtain ⟨α,S,f,X⟩:=A
  obtain ⟨β,T,g,Y⟩:=B
  simp only [X,Y,sum_mul]
  simp only [mul_sum]
  exact Made.sum (F:=fun i u v=>∑j∈T,hit u (f i)*hit v (g j))
    (fun i _=>Made.sum (F:=fun j=>atom m n (f i) (g j)) (fun _ _=>.unit _ _))

theorem realized (hp:p.Prime) (hq:q.Prime):
    Made p q (fun u v=>2-gap p q u v):=by
  have A:=unary hp.pos (all_one (by decide:0<1) hp.pos)
  have U:=times A (complement hq (0,0))
  have V:=times (basic p (0,0)) (basic q (0,0))
  have W:=times (basic p (0,1)) (basic q (0,0))
  have R:=times (complement hp (0,0)) (basic q (0,1))
  have T:=times (complement hp (0,1)) (complement hq (0,1))
  convert (((U.add V).add W).add R).add T using 1
  funext u v
  unfold gap score
  ring

theorem higher (hp:p.Prime) (hq:q.Prime) (K:2≤k):
    Made p q (fun u v=>(k:ℤ)-gap p q u v):=by
  convert (Made.constant hp.pos hq.pos (k-2)).add (realized hp hq) using 1
  funext u v
  omega

end Bell


end Rect

end Torus.Projection.Energy.Fill
