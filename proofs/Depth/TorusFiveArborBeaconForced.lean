import TorusFiveArborBeaconBinary
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

def Forced (p a t D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A:ZMod p):Prop:=
  Locked p a t D z f A ∨ (Sealed p a t D z f A ∧ TwoTones p (a+1) f A)

theorem Forced.base (U:Forced p a t D z f A):Sealed p a t D z f A:=by
  rcases U with ⟨O,d,L,W,S⟩|⟨V,_⟩
  · exact ⟨O,d,L,W,1,one_ne_zero,S 1 one_ne_zero⟩
  exact V

theorem Forced.step (U:Forced p (a+1) (t+1) D z f A)
    (E:Barren p D (k+1) (a+1) (n+1) z) (T:Tint p (a+2) (t+1) z f)
    (P:Present p (a+1) (f ∘ put i) A):Forced p a t D (child z i) (f ∘ put i) A:=by
  rcases U with V|⟨V,Z⟩
  · exact .inl (V.step E T P)
  refine .inr ⟨V.step E T P Z,?_⟩
  obtain ⟨C,M⟩:=Z
  exact ⟨C,fun u X=>M _ (put_lt i X)⟩

theorem Forced.high (O:2<p) (E:Barren p D t (a+t+1) n z)
    (T:Tint p (a+t+2) t z f) (X:x<p^(a+t+2))
    (U:Forced p (a+t+1) t D z f (f x)):
    DeepAt p (t+1) (a+t+2) D z x:=by
  induction t generalizing n x z f with
  | zero=>
    have J:=U.base.not_solid E
    unfold Solid at J
    push Not at J
    obtain ⟨y,Y,N⟩:=J
    exact finish_levels O (E.good.raise_height (Nat.le_succ n)) T X Y N.symm U.base.1
  | succ t ih=>
    have J:=E.good.high_odd O
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨i,x₁,X₁,rfl⟩:=breakdown X
    have P:Present p (a+t+2) (f ∘ put i) (f (put i x₁)):=⟨x₁,X₁,rfl⟩
    rw [at_child E.good.lip]
    exact ih (E.down i) (T.down E.good.lip i) X₁ (U.step E T P)

theorem binary_outside (T:Tint p (a+2) (t+1) z f) (H:Feasible p (a+2) n z)
    (li:l≠i) (S:Solid p (a+1) (f ∘ put l) B) (N:B≠A)
    (Z:TwoTones p (a+1) (f ∘ put i) A)
    (O:OpenLevels p (a+1) (t+1) D z f A) (J:t+1<D):
    Forced p a t D (child z i) (f ∘ put i) A:=by
  have P:=Nat.pow_pos (prime p).pos (n:=a+1)
  have V:Beyond p (a+1) f i A:=⟨l,li,0,P,fun G=>N ((S _ P).symm.trans G)⟩
  exact .inr ⟨⟨O.step H T V,t+1,by omega,J,outerBlank H T li S N⟩,Z⟩
end Torus.Pencil.Arbor.Depth
