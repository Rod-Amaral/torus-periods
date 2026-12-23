import TorusFiveArborOrbitRayInterpolate
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

theorem linked (L:Form F) (y:Pt) (t:K):Form (fun x=>F (link x y t)):=by
  obtain ⟨a,b,c,E⟩:=L
  refine ⟨a*(1-t),b*(1-t),c+t*(a*y.1+b*y.2),fun x=>?_⟩
  simp only [E,link];ring

theorem row_degree (T:Tangents S d) (U:u∈S):Shape d (T.value u):=by
  have E:=(Shape.prod (f:=T.lines u) (U:=univ) (fun i _=>T.form _ U i)).scale (T.scale u)
  rw [card_univ,Fintype.card_fin] at E
  exact E

theorem linked_degree (T:Tangents S d) (U:u∈S) (y:Pt) (t:K):
    Shape d (fun x=>T.value u (link x y t)):=by
  have E:=(Shape.prod (f:=fun i x=>T.lines u i (link x y t)) (U:=univ)
    (fun i _=>linked (T.form _ U i) y t)).scale (T.scale u)
  rw [card_univ,Fintype.card_fin] at E
  exact E

theorem row_mul (T:Tangents S d) (U:u∈S) (y:Pt) (t:K):
    T.value u (link u y t)=t^d*T.value u y:=by
  have E (i:Fin d):T.lines u i (link u y t)=t*T.lines u i y:=by
    rw [affine (T.form _ U i),T.van _ U i,sub_zero,zero_add]
  simp_rw [Tangents.value,E,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  ring

theorem row_swap (T:Tangents S d) (D:0<d) (U:u∈S) (V:v∈S):
    T.value u v=(-1:K)^(d+1)*T.value v u:=by
  by_cases W:u=v
  · subst v
    have H:=row_mul T U u 0
    rw [start,zero_pow D.ne',zero_mul] at H
    rw [H,mul_zero]
  exact T.sym _ U _ V W

structure Biform (T:Tangents S d) where
  value : Pt→Pt→K
  row : ∀u∈S,value u=T.value u
  swap : ∀x y,value x y=(-1:K)^(d+1)*value y x
  rule : ∀x y t,value x (link x y t)=t^d*value x y

end
end Torus.OrbitRay
