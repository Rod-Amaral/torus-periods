import TorusFiveArborBranchRayCell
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

theorem overflow (H:Lip 3 z)
    (Z:∀l:F,PartialPrefix 3 (k+1) D (child z l) (f ∘ put l) A) (V:d<D)
    (X:x<3^(k+1)) (C:f (put i x)=A) (I:(x:F)=h)
    (Y:y<3^(k+1)) (B₁:f (put l y)=A) (J:(y:F)=o) (L:l≠i)
    (G:3^k<weight k f A i h + weight k f A l o)
    (S:Bound 3 (k+2) d q 2 z (put i x)):
    ¬fits 3 2 d q ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
  intro K
  rw [weight_eq,weight_eq,←card_union_of_disjoint (cell_disjoint _ _ _ _ _ L)] at G
  have E:=union_subset (cell_sub k f A i h) (cell_sub k f A l o)
  have W:=S 0 (by omega) _ E (by
    intro w W
    refine ⟨by simp,?_⟩
    rcases mem_union.mp W with W|W
    · exact cell_fit H (Z i) V X C I (by simp [fits]) _ W
    exact cell_fit H (Z l) V Y B₁ J K _ W)
  rw [show k+2-(0+2)=k by omega] at W
  exact G.not_ge W

theorem reply (M:Rich (k+2) t D z f A) (H:Lip 3 z)
    (P:PartialPrefix 3 (k+2) d z f A)
    (Z:∀l:F,PartialPrefix 3 (k+1) D (child z l) (f ∘ put l) A)
    (K:t<d) (V:d<D) (L:l≠i)
    (X:x<3^(k+1)) (C:f (put i x)=A) (I:(x:F)=h)
    (Y:y<3^(k+1)) (B₁:f (put l y)=A) (J:(y:F)=o)
    (W:v<3^(k+1)) (B₂:f (put l v)=A) (J':(v:F)=e) (N:e≠o)
    (G:3^k<weight k f A i h + weight k f A l o)
    (G':3^k<weight k f A i h + weight k f A l e):
    (3:ℤ)^(d+1)∣z (put l y)-z (put i x):=by
  by_contra D₁
  obtain ⟨r,R,F₁⟩:=slope P L X Y C B₁ D₁
  obtain ⟨q,q',U,U',N',Q,Q'⟩:=M d K V r R _ (put_lt i X) C
  have E:¬(3:ℤ)∣(put l y:ℤ)-put i x:=by
    change ¬(↑(3:ℕ):ℤ)∣(put l y:ℤ)-put i x
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,put_cast]
    exact Ne.symm L
  have F₂:(3:ℤ)^(d+2)∣z (put l v)-z (put l y):=by
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ V).trans (Z l _ Y B₁ _ W B₂))
  have E₁:(3:ℤ)∣((put l v:ℤ)-put i x)-((put l y:ℤ)-put i x):=by
    rw [sub_sub_sub_cancel_right,dx];exact dvd_mul_right _ _
  have E₂:¬(3:ℤ)^2∣((put l v:ℤ)-put i x)-((put l y:ℤ)-put i x):=by
    rw [sub_sub_sub_cancel_right,dx,pow_two,show (3:ℤ)=(↑(3:ℕ):ℤ) by norm_num,
      Int.mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0),
      ←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,J,J']
    exact Ne.symm N
  rcases choices R U U' N' E E₁ E₂ F₁ with T|T|T|T
  · exact overflow H Z V X C I Y B₁ J L G Q T
  · exact overflow H Z V X C I Y B₁ J L G Q' T
  · exact overflow H Z V X C I W B₂ J' L G' Q (transfer_output F₂ T)
  exact overflow H Z V X C I W B₂ J' L G' Q' (transfer_output F₂ T)
end Torus.Pencil.Arbor.Depth.BranchRay
