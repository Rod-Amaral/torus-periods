import TorusFiveArborBarrierRate
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

def TwoTones (p a:ℕ) (f:ℕ→ZMod p) (A:ZMod p):Prop:=
  ∃B:ZMod p, ∀u<p^a,f u=A ∨ f u=B

def Sealed (p a t D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A:ZMod p):Prop:=
  OpenLevels p a t D z f A ∧ ∃d:ℕ,t<d ∧ d<D ∧
  ∃r:ZMod p,r≠0 ∧ Blank p a d z f A r

theorem Sealed.not_solid (U:Sealed p a t D z f A) (E:Barren p D k a n z):
    ¬Solid p (a+1) f A:=by
  rintro C
  obtain ⟨O,d,L,W,r,R,V⟩:=U
  apply E.reject (t:=d) (k:=D-(d+1)) (r:=r) (by omega)
  · exact fun y Y w Z=>V.same y Y w Z (C y Y) (C w Z)
  · exact R
  · exact fun y Y=>V.clear y Y (C y Y)
  intro j J
  exact (O (d+1+j) (by omega) (by omega)).fill C

theorem Sealed.next (U:Sealed p (a+1) (t+1) D z f A) (L:Lip p z)
    (all:∀l:F,Present p (a+1) (f ∘ put l) A) (i:F):
    Sealed p a (t+1) D (child z i) (f ∘ put i) A:=by
  obtain ⟨O,d,J,W,r,R,Q⟩:=U
  exact ⟨fun j M N=>(O j M N).down L i,d,J,W,r,R,Q.down L all i⟩

theorem Sealed.out (U:Sealed p (a+1) (t+1) D z f A)
    (E:Barren p D (k+1) (a+1) (n+1) z) (P:Present p (a+1) (f ∘ put i) A):
    Beyond p (a+1) f i A:=by
  by_contra M
  unfold Beyond at M
  push Not at M
  have K:∀l:F,Present p (a+1) (f ∘ put l) A:=by
    intro l
    by_cases V:l=i
    · exact V.symm ▸ P
    have X:=Nat.pow_pos (prime p).pos (n:=a+1)
    exact ⟨0,X,M l V _ X⟩
  have B:i+1≠i:=by simp
  exact (U.next E.good.lip K _).not_solid (E.down (i+1)) (M _ B)

theorem Sealed.step (U:Sealed p (a+1) (t+1) D z f A)
    (E:Barren p D (k+1) (a+1) (n+1) z) (T:Tint p (a+2) (t+1) z f)
    (P:Present p (a+1) (f ∘ put i) A) (Z:TwoTones p (a+2) f A) :
    Sealed p a t D (child z i) (f ∘ put i) A:=by
  have B:=U.out E P
  refine ⟨U.1.step E.good T B,?_⟩
  by_cases K:∀l:F,Present p (a+1) (f ∘ put l) A
  · obtain ⟨d,J,W,V⟩:=(U.next E.good.lip K i).2
    exact ⟨d,by omega,W,V⟩
  obtain ⟨_,d,J,W,_⟩:=U
  obtain ⟨C,M⟩:=Z
  push Not at K
  obtain ⟨l,L⟩:=K
  have h:l≠i:=by rintro rfl;exact L P
  unfold Present at L
  push Not at L
  have S:Solid p (a+1) (f ∘ put l) C:=fun y Y=>
    (M _ (put_lt l Y)).resolve_left (L y Y)
  have N:C≠A:=by
    have Y:=Nat.pow_pos (prime p).pos (n:=a+1)
    exact fun V=>L 0 Y ((S 0 Y).trans V)
  exact ⟨t+1,by omega,by omega,outerBlank E.good T h S N⟩
end Torus.Pencil.Arbor.Depth
