import TorusFiveArborTiltCode
import TorusFivePairedCode
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
variable {α:Type} {h:Finset ι→α} {u v:ℤ→ℤ}

open Law
variable [Fact p.Prime] {X Y:ι→ZMod p} {W:Finset ι}
local notation "F" => ZMod p

def quadratics (p:ℕ) [Fact p.Prime]:AddSubgroup (ZMod p→ZMod p) where
  carrier:={v | ∃a b c:ZMod p, ∀x,v x=a*x^2+b*x+c}
  zero_mem':=⟨0,0,0,fun _=>by simp⟩
  add_mem':=by
    rintro u v ⟨a,b,c,h⟩ ⟨d,e,g,j⟩
    exact ⟨a+d,b+e,c+g,fun x=>by rw [Pi.add_apply,h,j];ring⟩
  neg_mem':=by
    rintro u ⟨a,b,c,h⟩
    exact ⟨-a,-b,-c,fun x=>by rw [Pi.neg_apply,h];ring⟩

theorem interpolate (big:5≤p):Separated (quadratics p):=by
  rintro v w ⟨a,b,c,g⟩ ⟨d,e,f,h⟩ T L E
  rw [ZMod.card] at L
  have K (x:F) (hx:x∈T):(a-d)*x^2+(b-e)*x+(c-f)=0:=by
    linear_combination E x hx - g x + h x
  obtain ⟨u,v',w'⟩:=Paired.eq_quad (by omega:2<T.card) K
  funext x
  rw [g,h,sub_eq_zero.mp u,sub_eq_zero.mp v',sub_eq_zero.mp w']

theorem cancelQuad (co:m.Coprime p):Cancel m (quadratics p):=by
  rintro v ⟨a,b,c,K⟩
  have N:(m:F)≠0:=by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Fact.out (p:=p.Prime)).coprime_iff_not_dvd.mp co.symm
  refine ⟨a/m,b/m,c/m,fun x=>?_⟩
  have E:=K x
  rw [Pi.smul_apply,nsmul_eq_mul] at E
  field_simp
  linear_combination E

def Parabolic (X Y:ι→F) (W:Finset ι):Prop:=
  Frame X W ∧ ∃a b c:F, a≠0 ∧ ∀i∈W,Y i=a*(X i)^2+b*X i+c

theorem Parabolic.inCode (H:Parabolic X Y W):recordAt X Y W∈quadratics p:=by
  obtain ⟨a,b,c,_,E⟩:=H.2
  refine ⟨a,b,c,fun x=>?_⟩
  obtain ⟨i,hi,rfl⟩:=H.1.onto x
  exact (H.1.value hi Y).trans (E i hi)

#print axioms cancelQuad

end Rigid

end Torus.Projection
