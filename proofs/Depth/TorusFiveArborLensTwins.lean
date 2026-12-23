import TorusFiveArborLensWoven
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

theorem row_gain (L:Lip 3 z)
    (G:∀i:F,Gain m D (child z i) (f ∘ put i) A)
    (X:x<3^(m+1)) (Y:y<3^(m+1)) (C:f x=A) (E:f y=A)
    (P:0<e) (J:e≤m) (Q:(3:ℤ)^e∣(y:ℤ)-x):(3:ℤ)^(e+D)∣z y-z x:=by
  obtain ⟨e,rfl⟩:=Nat.exists_eq_succ_of_ne_zero P.ne'
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨l,v,V,rfl⟩:=breakdown Y
  have K:=same_input Q
  subst l
  rw [dx,pow_succ'] at Q
  rw [dy L,show e+1+D=e+D+1 by omega,pow_succ']
  exact mul_dvd_mul_left _ (through (L.sub i) (G i) U V C E (by omega:e<m)
    ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp Q))

theorem twins (J:t≤m) (H:3^m<groupSize 3 (m+1) f A):
    ∃x<3^(m+1),f x=A ∧ ∃v<3^(m+1),f v=A ∧ Exact 3 t ((v:ℤ)-x):=by
  let f₁:ℕ→F:=fun u=>f (u/3)
  let S:=band 3 (m+1) f₁ (0:F) A
  have P:3^m<S.card:=by
    unfold S;rw [band_card]
    simpa only [f₁,Function.comp_def,put_div] using H
  have B:∀w∈S,w<3^(m+2) ∧ (w:F)=0:=by
    intro w W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact ⟨put_lt _ (mem_range.mp (mem_filter.mp Y).1),put_cast _ _⟩
  obtain ⟨q,Q,q',Q',E⟩:=adjacent (Nat.succ_pos t) (by omega) B P
  obtain ⟨x,X,rfl⟩:=mem_image.mp Q
  obtain ⟨v,V,rfl⟩:=mem_image.mp Q'
  obtain ⟨X,C⟩:=mem_filter.mp X
  obtain ⟨V,Z⟩:=mem_filter.mp V
  simp only [f₁,put_div] at C Z
  refine ⟨x,mem_range.mp X,C,v,mem_range.mp V,Z,?_⟩
  rw [Exact,dx,pow_succ' _ (t+1),pow_succ' _ t,
    Int.mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0),
    Int.mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)] at E
  rw [Exact,pow_succ']
  exact E
end Torus.Pencil.Arbor.Depth.Lens
