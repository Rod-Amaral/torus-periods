import TorusFiveArborBranchRayScaledWorld
namespace Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve

theorem World.down (G:World k (t+2) (n+1) D z f A B) (i:F):
    World k (t+1) n D (child z i) (f ∘ put i) A B:=by
  refine ⟨G.good.restrict i,G.tint.down G.good.lip i,G.binary.down i,G.ne,G.split.down i,?_⟩
  intro Q
  have P:=G.shelter (G.split.rise Q)
  have W:=G.split.flip G.binary G.ne
  constructor
  · exact P.shield.down G.good G.tint (Visible.of_common G.ne (fun l _=>(W.down l).find))
  · obtain ⟨y,Y,C⟩:=(W.down (i+1)).find
    exact P.openAt.step G.good G.tint ⟨i+1,by simp,y,Y,fun E=>G.ne (E.symm.trans C)⟩
  intro _
  apply (P.rich (by omega)).down G.good G.tint G.ne Q
  exact fun l _ j=>((W.down l).down j).count.1

theorem World.nine (G:World k 1 n D z f A B) (Q:3^(k+1)<groupSize 3 (k+2) f A)
    (J:1<D):Gain (k+2) D z f A:=by
  have C:Cover k A 1 f:=by
    exact ⟨fun i=>(G.split.down i).count,Q,fun L=>(Nat.lt_irrefl 0 L).elim⟩
  exact C.gain (G.shelter Q) G.good G.tint G.binary G.ne J

def Tight (k t D R:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop :=
  ∀d:ℕ,t<d→d<D→∀r:F,r≠0→∀x<3^(k+t+1),f x=A→load (k+t+1) d r z x<R

theorem Tight.down (M:Tight k (t+1) D R z f A)
    (G:World k (t+1) n D z f A B)
    (L:R≤3*q) (Q:∀l:F,groupSize 3 (k+t+1) (f ∘ put l) A<3*q) (i:F):
    Tight k t D q (child z i) (f ∘ put i) A:=by
  intro d K W r P x X C
  by_cases E:d=t+1
  · subst d
    have H:=Duet.reset (a:=k+t) (i:=i) (q:=3*q-1) G.binary G.ne G.good G.tint (fun l _=>by
      have :=Q l;omega)
    have :=H.bound x X C r P
    have :=Q i
    omega
  have Y:=M _ (by omega) W r P _ (put_lt i X) C
  rw [←add_assoc k t 1,load_step G.good.lip] at Y
  omega

theorem Tight.dominate (M:Tight k t D R z f A) (H:Lip 3 z)
    (T:Tint 3 (k+t+1) t z f) (J:t<D)
    (Z:PartialPrefix 3 (k+t) D (child z l) (f ∘ put l) A)
    (Q:R≤groupSize 3 (k+t) (f ∘ put l) A) (P:0<R):
    PartialPrefix 3 (k+t+1) D z f A:=by
  obtain ⟨y,Y⟩:=card_pos.mp (P.trans_le Q)
  obtain ⟨U,B₁⟩:=mem_filter.mp Y
  have B₂:=mem_range.mp U
  suffices K:∀d:ℕ,t<d→d≤D→PartialPrefix 3 (k+t+1) d z f A from K D J le_rfl
  intro d L
  induction d,L using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d L ih=>
    intro W x X C v V E
    have B₃ (x:ℕ) (X:x<3^(k+t+1)) (C:f x=A):(3:ℤ)^(d+1)∣z (put l y)-z x:=by
      obtain ⟨i,u,U₁,rfl⟩:=breakdown X
      by_cases O:l=i
      · subst i
        rw [dy H,pow_succ']
        exact mul_dvd_mul_left _ ((pow_dvd_pow _ (show d≤D by omega)).trans (Z _ U₁ C _ B₂ B₁))
      by_contra D₁
      obtain ⟨r,R₁,F₁⟩:=slope (ih (by omega)) O U₁ B₂ C B₁ D₁
      have K₁:=Halves.mass_cost O U₁ B₂ B₁ Z (by omega) F₁ H
      exact (M d L W r R₁ _ X C).not_ge (Q.trans K₁)
    have D₁:=dvd_sub (B₃ _ X C) (B₃ _ V E)
    rwa [sub_sub_sub_cancel_left] at D₁

end Torus.Pencil.Arbor.Depth.BranchRay.Scaled
