import TorusFiveArborFringeBase
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Fringe
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

structure Large (a K c:ℕ):Prop where
  kp:0<K
  ks:K≤a+1
  bound:∀v:ℕ,K≤v → v≤a+1 → 2*v+c≤heightIndex 3 v
  height:4*3^(3*(K-1+c)+4)≤3+2*(a+1)

theorem mass_pos (L:0<mass a 0 f):Moves 3 (a+2) f:=by
  by_contra M
  rw [mass,ite_eq_right M] at L
  omega

theorem Stage.terminal (G:Stage a D c 0 z f) (S:Large a K c)
    (J:Joined (a+1) D z f):mass a 0 f=0:=by
  by_contra! L
  have V:=mass_pos (Nat.pos_of_ne_zero L)
  obtain ⟨i,l,I,M⟩:=G.good.duplicate (by decide)
  have Q:Match 3 (a+1) D z i l:=by
    intro x X y Y
    apply J _ (put_lt i X) (G.all V (put_lt i X)) _ (put_lt l Y) (G.all V (put_lt l Y))
    exact (G.tint.diff (put_lt i X) (put_lt l Y)).mpr (match_one G.good.lip M x X y Y)
  exact (deep_limit Q G.good I G.small S.kp S.ks S.bound (G.silent V i)
    (G.silent V l)).not_ge S.height


theorem triples (v:F→ℕ):∑i:F,v i=v 0+v 1+v 2:=by
  rw [show (univ:Finset F)={0,1,2} by decide]
  simp [show (0:F)≠2 by decide,show (1:F)≠2 by decide,add_assoc]

theorem pair_mass (X:3^(t+1)<3*mass a (t+1) f):
    ∃i l:F,l≠i ∧ 0<mass a t (f ∘ put l) ∧ 3^t<3*mass a t (f ∘ put i):=by
  rw [mass,triples,pow_succ'] at X
  have P₀:=low (f ∘ put (0:F)) a t
  have P₁:=low (f ∘ put (1:F)) a t
  have P₂:=low (f ∘ put (2:F)) a t
  by_contra! L
  have Q (i l:F) (I:l≠i):mass a t (f ∘ put l)=0 ∨ 3*mass a t (f ∘ put i)≤3^t:=by
    by_cases M:0<mass a t (f ∘ put l)
    · exact .inr (L i l I M)
    exact .inl (by omega)
  have :=Q 0 1 (by decide)
  have :=Q 0 2 (by decide)
  have :=Q 1 0 (by decide)
  have :=Q 1 2 (by decide)
  have :=Q 2 0 (by decide)
  have :=Q 2 1 (by decide)
  omega

def Rich (m D:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop:=
  ∃A B:F,A≠B ∧ Appears m D z f A ∧ Appears m D z f B

theorem Stage.rich (G:Stage a D c t z f) (X:3^t<3*mass a t f):Rich (a+t+1) D z f:=by
  induction t generalizing z f with
  | zero=>
    have M:=mass_pos (a:=a) (f:=f) (by omega)
    obtain ⟨u,U,v,V,N⟩:=M
    have H:=mass_pos (a:=a) (f:=f) (by omega)
    exact ⟨_,_,N,⟨u,U,rfl,G.all H U⟩,v,V,rfl,G.all H V⟩
  | succ t ih=>
    obtain ⟨i,l,I,P,Y⟩:=pair_mass X
    obtain ⟨A,B,N,L,R⟩:=ih (G.down I P) Y
    exact ⟨A,B,N,L.up G.good,R.up G.good⟩

end Torus.Pencil.Arbor.Depth.Fringe
