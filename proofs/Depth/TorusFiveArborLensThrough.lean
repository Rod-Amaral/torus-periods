import TorusFiveArborLensMany
namespace Torus.Pencil.Arbor.Depth.Lens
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
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}

theorem SpreadAll.down (M:SpreadAll (m+2) (t+1) D z f A)
    (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) (t+1) z f)
    (N:A≠B) (G:0<t→∀l:F,l≠i→3^m<groupSize 3 (m+1) (f ∘ put l) B)
    (V:t≤m):
    SpreadAll (m+1) t D (child z i) (f ∘ put i) A:=by
  intro d K W r R x X C s P J
  by_cases L:d=t+1
  · subst d
    exact many H T X C R N (G (by omega)) P (by omega)
  obtain ⟨q,q',U,E,O,Z⟩:=M _ (by omega) W r R _ (put_lt i X) C s P (by omega)
  exact ⟨_,_,U,E,O.down H.lip,Z.down H.lip⟩

theorem same_input (V:(3:ℤ)^(e+1)∣(put l y:ℤ)-put i x):l=i:=by
  have B:(↑(3:ℕ):ℤ)∣(put l y:ℤ)-put i x:=(dvd_pow_self _ (Nat.succ_ne_zero e)).trans V
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at B
  simpa only [Int.cast_natCast,put_cast] using B.symm

theorem through (L:Lip 3 z) (G:Gain m D z f A)
    (X:x<3^m) (Y:y<3^m) (C:f x=A) (E:f y=A)
    (J:e<m) (Q:(3:ℤ)^e∣(y:ℤ)-x):(3:ℤ)^(e+D)∣z y-z x:=by
  induction m generalizing z f x y e with
  | zero=>omega
  | succ m ih=>
    cases e with
    | zero=>rw [zero_add];exact G.share _ X C _ Y E
    | succ e=>
      obtain ⟨i,u,U,rfl⟩:=breakdown X
      obtain ⟨l,v,V,rfl⟩:=breakdown Y
      have :=same_input Q
      subst l
      rw [dx,pow_succ'] at Q
      rw [dy L,show e+1+D=e+D+1 by omega,pow_succ']
      exact mul_dvd_mul_left _ (ih (L.sub i) (G.down i) U V C E (by omega:e<m)
        ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp Q))
end Torus.Pencil.Arbor.Depth.Lens
