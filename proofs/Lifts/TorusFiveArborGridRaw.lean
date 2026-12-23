import TorusFiveArborGridImpossible
import TorusFiveArborPoolSection
import TorusFiveArborNineBound
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

open Torus.Compression.SectionLine Torus.Compression.SquareNine
variable {g:ℕ→ℤ} {q:ℕ} {ι:Type} {G:ι→Point}

def Raw (q:ℕ) (g:ℕ→ℤ):Prop:=
  ∀i<q,∀j<q,∀l<q,i≠j → i≠l → j≠l → ¬Line q q (i,g i) (j,g j) (l,g l)

def stretch (m:ℕ) (g:ℕ→ℤ) (x:ℕ):ℤ:=(3:ℤ)^(m+1)*g (x%3^(m+2))

theorem stretch_flat (m:ℕ) (g:ℕ→ℤ) (x y:ℕ):
    (3:ℤ)^(m+1)∣stretch m g y-stretch m g x:=by
  rw [stretch,stretch,←mul_sub]
  exact dvd_mul_right _ _

theorem stretch_lip (m:ℕ) (g:ℕ→ℤ):Lip 3 (stretch m g):=by
  intro j x y D
  rcases le_or_gt j (m+1) with J|J
  · exact (pow_dvd_pow _ J).trans (stretch_flat _ _ _ _)
  have V:((3:ℕ):ℤ)^(m+2)∣(y:ℤ)-x:=(pow_dvd_pow _ J).trans D
  rw [←Int.natCast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at V
  change x%3^(m+2)=y%3^(m+2) at V
  simp [stretch,V]

theorem stretch_pt (X:x<3^(m+2)) (g:ℕ→ℤ):
    pt 3 (stretch m g) x=scale 1 (3^(m+2)) (x,g x):=by
  simp only [pt,Torus.Compression.SectionLine.scale,stretch,Nat.mod_eq_of_lt X,Nat.cast_one,one_mul,Nat.cast_pow,
    Nat.cast_ofNat,Prod.mk.injEq,true_and]
  rw [←mul_assoc,←pow_succ']

theorem Raw.board (H:Raw (3^(m+2)) g):Board m (stretch m g):=by
  refine ⟨⟨stretch_lip _ _,?_⟩,fun x _ y _=>stretch_flat _ _ x y⟩
  intro i X j U l V A B C D
  apply H _ X _ U _ V A B C
  rw [stretch_pt X,stretch_pt U,stretch_pt V] at D
  apply (scale_line (by decide:0<1) (by positivity:0<3^(m+2))).mp
  rw [one_mul,←pow_add]
  rwa [show m+2+(m+2)=m+2+(m+1)+1 by omega]

theorem small (H:Raw 9 g):False:=by
  have K:Cap (1*9) (1*9) (fun u:Fin 9=>((u.val:ℤ),g u.val)):=by
    intro i j k ij ik jk
    exact H _ i.isLt _ j.isLt _ k.isLt (Fin.val_injective.ne ij)
      (Fin.val_injective.ne ik) (Fin.val_injective.ne jk)
  have B:=occupied (r:=1) (s:=1) (by decide) K 0 0 univ
    (fun x _=>⟨x,by simp,by simp [Int.modEq_iff_dvd]⟩)
  simp at B

theorem impossible (H:Raw (3^(m+2)) g):False:=by
  cases m with
  | zero=>exact small H
  | succ m=>exact H.board.impossible (Nat.succ_pos _)

end Grid

end Three

end Last

end Torus.Chain.Canopy
