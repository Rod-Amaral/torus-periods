import TorusFiveArborBranchRayOverflow
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

def Links (m:ℕ) (f:ℕ→F) (A i l:F):Prop:=
  ∃h o e:F,e≠o ∧ 0<weight m f A i h ∧ 0<weight m f A l o ∧ 0<weight m f A l e ∧
    3^m<weight m f A i h+weight m f A l o ∧ 3^m<weight m f A i h+weight m f A l e

theorem child_same (H:Lip 3 z)
    (Z:PartialPrefix 3 (k+1) D (child z i) (f ∘ put i) A) (V:d<D)
    (X:x<3^(k+1)) (C:f (put i x)=A)
    (Y:y<3^(k+1)) (J:f (put i y)=A):
    (3:ℤ)^(d+1)∣z (put i y)-z (put i x):=by
  rw [dy H,pow_succ']
  exact mul_dvd_mul_left _ ((pow_dvd_pow _ V.le).trans (Z _ X C _ Y J))

theorem Links.force (G:Links k f A i l)
    (M:Rich (k+2) t D z f A) (H:Lip 3 z)
    (P:PartialPrefix 3 (k+2) d z f A)
    (Z:∀l:F,PartialPrefix 3 (k+1) D (child z l) (f ∘ put l) A)
    (K:t<d) (V:d<D) (L:l≠i)
    (U:u<3^(k+1)) (C:f (put i u)=A) (W:w<3^(k+1)) (E:f (put l w)=A):
    (3:ℤ)^(d+1)∣z (put l w)-z (put i u):=by
  obtain ⟨h,o,e,N,U₁,V₁,W₁,Q,Q'⟩:=G
  obtain ⟨x,X,I,B₁⟩:=witness U₁
  obtain ⟨y,Y,J,B₂⟩:=witness V₁
  obtain ⟨v,V₂,J',B₃⟩:=witness W₁
  have T:=reply M H P Z K V L X I B₁ Y J B₂ V₂ J' B₃ N Q Q'
  have O:=child_same H (Z i) V U C X I
  have R:=child_same H (Z l) V Y J W E
  simpa only [sub_add_sub_cancel] using dvd_add R (dvd_add T O)

theorem stitch (M:Rich (k+2) t D z f A) (H:Lip 3 z)
    (T:Tint 3 (k+2) t z f)
    (Z:∀l:F,PartialPrefix 3 (k+1) D (child z l) (f ∘ put l) A)
    (G:∀i:F,l≠i→Links k f A i l ∨ Links k f A l i)
    (Y:y<3^(k+1)) (J:f (put l y)=A) (L:t<D):
    PartialPrefix 3 (k+2) D z f A:=by
  suffices K:∀d:ℕ,t<d→d≤D→PartialPrefix 3 (k+2) d z f A from K D L le_rfl
  intro d R
  induction d,R using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d R ih=>
    intro W x X C v V E
    have B₁ (x:ℕ) (X:x<3^(k+2)) (C:f x=A):(3:ℤ)^(d+1)∣z (put l y)-z x:=by
      obtain ⟨i,u,U,rfl⟩:=breakdown X
      by_cases O:l=i
      · subst i;exact child_same H (Z l) W U C Y J
      rcases G _ O with Q|Q
      · exact Q.force M H (ih (by omega)) Z R W O U C Y J
      rw [←neg_sub,dvd_neg]
      exact Q.force M H (ih (by omega)) Z R W (Ne.symm O) Y J U C
    have P:=dvd_sub (B₁ _ X C) (B₁ _ V E)
    rwa [sub_sub_sub_cancel_left] at P
end Torus.Pencil.Arbor.Depth.BranchRay
