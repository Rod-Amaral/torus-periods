import TorusFiveArborOrchardMatch
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

def AllPairs (p a t D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p):Prop:=
  ∀A B:ZMod p,A≠B → Present p (a+1) f A → Present p (a+1) f B → Survives p a t D z f A B

theorem child_present (V:Present p a (f ∘ put i) A):Present p (a+1) f A:=by
  obtain ⟨x,X,U⟩:=V
  exact ⟨put i x,put_lt i X,U⟩

theorem AllPairs.down (G:AllPairs p (a+1) (t+1) D z f)
    (E:Barren p D (t+1) (a+1) (n+1) z) (T:Tint p (a+2) (t+1) z f)
    (L:t+1<D) (i:F):AllPairs p a t D (child z i) (f ∘ put i):=by
  intro A B N U V
  exact (G A B N (child_present U) (child_present V)).step E T U V N L

theorem AllPairs.agree (G:AllPairs p (a+1) (t+1) D z f) (odd:2<p)
    (E:Barren p D (t+1) (a+1) (n+1) z) (T:Tint p (a+2) (t+1) z f)
    (L:t+1<D)
    (I₁:Near p (a+1) (f ∘ put i) A) (L₁:Near p (a+1) (f ∘ put l) B):
    A=B:=by
  by_contra N
  have P:=G A B N (child_present I₁.many.present) (child_present L₁.many.present)
  rcases P with V|V|⟨V,_⟩
  · exact N (match_canopy E T V.1 L L₁ (near_canopy odd I₁)).symm
  · exact N (match_canopy E T V.1 L I₁ (near_canopy odd L₁))
  exact N (match_canopy E T V L L₁ (near_canopy odd I₁)).symm

def Predicted (p m b:ℕ) (f g:ℕ→ZMod p):Prop:=
  ∀u<p^b,Near p m (fun x=>f (u+p^b*x)) (g u)

theorem Predicted.down (Q:Predicted p m (b+1) f g) (i:F):
    Predicted p m b (f ∘ put i) (g ∘ put i):=by
  intro u U
  have K:=Q _ (put_lt i U)
  have J:(fun x=>f (put i u+p^(b+1)*x))=(fun x=>(f ∘ put i) (u+p^b*x)):=by
    funext x
    simp only [Function.comp_apply,put,pow_succ']
    ring_nf
  rw [J] at K
  exact K

theorem Predicted.merge (Q:Predicted p (a+1) b f g) (odd:2<p)
    (G:AllPairs p (a+b) (t+b) D z f)
    (E:Barren p D (t+b) (a+b) n z) (T:Tint p (a+b+1) (t+b) z f) (L:t+b<D):
    ∃A:F,Near p (a+b+1) f A ∧ ∀u<p^b,g u=A:=by
  induction b generalizing z f g n with
  | zero=>
    refine ⟨g 0,by simpa using Q 0 (by simp),?_⟩
    intro u U
    rw [pow_zero] at U
    rw [show u=0 by omega]
  | succ b ih=>
    have h:=E.good.high_odd odd
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have J (i:F):∃A:F,Near p (a+b+1) (f ∘ put i) A ∧
        ∀u<p^b,(g ∘ put i) u=A:=
      ih (Q.down i) (G.down E T L i) (E.down i) (T.down E.good.lip i) (by omega)
    choose c B R using J
    have V (i:F):c i=c 0:=G.agree odd E T L (B i) (B 0)
    refine ⟨c 0,Near.merge (fun i=>by rw [←V i];exact B i),?_⟩
    intro u U
    obtain ⟨i,x,X,rfl⟩:=breakdown U
    exact (R _ _ X).trans (V i)
end Torus.Pencil.Arbor.Depth
