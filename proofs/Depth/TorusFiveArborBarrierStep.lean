import TorusFiveArborBarrierPass
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy

theorem Locked.out (U:Locked p (a+1) (t+1) D z f A)
    (E:Barren p D (k+1) (a+1) (n+1) z) (P:Present p (a+1) (f ∘ put i) A):
    Beyond p (a+1) f i A:=by
  by_contra M
  unfold Beyond at M
  push Not at M
  obtain ⟨O,d,L,W,S⟩:=U
  obtain ⟨x,X,C⟩:=P
  have B:i+1≠i:=by simp
  have Z₀:=M _ B
  have T:=S.pass E.good.lip B.symm X C
  have V:=T 1 one_ne_zero
  apply (E.down (i+1)).reject (t:=d) (k:=D-(d+1)) (r:=1) (by omega)
  · exact fun y Y w Z=>V.same y Y w Z (Z₀ y Y) (Z₀ w Z)
  · exact one_ne_zero
  · exact fun y Y=>V.clear y Y (Z₀ y Y)
  intro j J
  exact ((O (d+1+j) (by omega) (by omega)).down E.good.lip (i+1)).fill Z₀

theorem Locked.step (U:Locked p (a+1) (t+1) D z f A)
    (E:Barren p D (k+1) (a+1) (n+1) z) (T:Tint p (a+2) (t+1) z f)
    (P:Present p (a+1) (f ∘ put i) A):
    Locked p a t D (child z i) (f ∘ put i) A:=by
  have B:=U.out E P
  obtain ⟨O,d,L,W,S⟩:=U
  by_cases V:∃l:F,l≠i ∧ ∃y<p^(a+1),f (put l y)=A
  · obtain ⟨l,li,y,Y,C⟩:=V
    exact ⟨O.step E.good T B,d,by omega,W,S.pass E.good.lip li Y C⟩
  push Not at V
  exact O.lock E.good T (by omega) V

def Survives (p a t D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A B:ZMod p):Prop:=
  Locked p a t D z f A ∨ Locked p a t D z f B ∨
    (OpenLevels p a t D z f A ∧ OpenLevels p a t D z f B)

theorem Survives.step (U:Survives p (a+1) (t+1) D z f A B)
    (E:Barren p D (k+1) (a+1) (n+1) z) (T:Tint p (a+2) (t+1) z f)
    (P:Present p (a+1) (f ∘ put i) A) (Q:Present p (a+1) (f ∘ put i) B)
    (N:A≠B) (small:t+1<D):
    Survives p a t D (child z i) (f ∘ put i) A B:=by
  rcases U with V|V|⟨G,J⟩
  · exact .inl (V.step E T P)
  · exact .inr (.inl (V.step E T Q))
  by_cases F₁:Beyond p (a+1) f i A
  · by_cases F₂:Beyond p (a+1) f i B
    · exact .inr (.inr ⟨G.step E.good T F₁,J.step E.good T F₂⟩)
    unfold Beyond at F₂
    push Not at F₂
    exact .inl (G.lock E.good T small (fun l li y Y=>fun D'=>N (D'.symm.trans (F₂ l li y Y))))
  unfold Beyond at F₁
  push Not at F₁
  exact .inr (.inl (J.lock E.good T small (fun l li y Y=>
    fun D'=>N ((F₁ l li y Y).symm.trans D'))))
end Torus.Pencil.Arbor.Depth
