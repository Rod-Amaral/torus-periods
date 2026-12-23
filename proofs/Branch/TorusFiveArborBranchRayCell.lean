import TorusFiveArborBranchRayNine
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

def weight (k:ℕ) (f:ℕ→F) (A i h:F):ℕ:=
  groupSize 3 k ((f ∘ put i) ∘ put h) A

def cell (k:ℕ) (f:ℕ→F) (A i h:F):Finset ℕ:=
  (band 3 k (f ∘ put i) h A).image (put i)

theorem weight_eq (k:ℕ) (f:ℕ→F) (A i h:F):
    weight k f A i h=(cell k f A i h).card:=by
  rw [cell,card_image_of_injective _ (put_injective i),band_card]
  rfl

theorem cell_sub (k:ℕ) (f:ℕ→F) (A i h:F):
    cell k f A i h ⊆ range (3^(k+2)):=by
  intro w W
  obtain ⟨u,U,rfl⟩:=mem_image.mp W
  exact mem_range.mpr (put_lt i (mem_range.mp (band_subset h A U)))

theorem cell_disjoint (k:ℕ) (f:ℕ→F) (A h o:F) (L:l≠i):
    Disjoint (cell k f A i h) (cell k f A l o):=by
  apply disjoint_left.mpr
  intro w W V
  obtain ⟨x,_,rfl⟩:=mem_image.mp W
  obtain ⟨y,_,E⟩:=mem_image.mp V
  apply L
  simpa only [put_cast] using congrArg (fun u:ℕ=>(u:F)) E

theorem witness (G:0<weight k f A i h):
    ∃x<3^(k+1),f (put i x)=A ∧ (x:F)=h:=by
  unfold weight groupSize at G
  obtain ⟨u,U⟩:=card_pos.mp G
  obtain ⟨U,C⟩:=mem_filter.mp U
  exact ⟨put h u,put_lt h (mem_range.mp U),C,put_cast h u⟩

theorem cell_fit (H:Lip 3 z)
    (Z:PartialPrefix 3 (k+1) D (child z i) (f ∘ put i) A) (V:d<D)
    (X:x<3^(k+1)) (C:f (put i x)=A) (I:(x:F)=h)
    (K:fits 3 2 d q ((put i x:ℤ)-y) (z (put i x)-z y)):
    ∀w∈cell k f A i h,fits 3 2 d q ((w:ℤ)-y) (z w-z y):=by
  intro w W
  obtain ⟨u,U,rfl⟩:=mem_image.mp W
  obtain ⟨v,Y,rfl⟩:=mem_image.mp U
  obtain ⟨Y,E⟩:=mem_filter.mp Y
  have P:(↑(3:ℕ):ℤ)^2∣(put i (put h v):ℤ)-put i x:=by
    rw [dx,pow_two,Int.mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0),
      ←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,I]
  have Q:(↑(3:ℕ):ℤ)^(d+2)∣z (put i (put h v))-z (put i x):=by
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ V).trans (Z _ X C _ (put_lt h (mem_range.mp Y)) E))
  apply transfer_output (y:=put i x) Q
  apply Int.ModEq.trans K
  rw [Int.modEq_iff_dvd,←mul_sub,sub_sub_sub_cancel_right,add_comm 2,pow_add,mul_assoc]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right P _)
end Torus.Pencil.Arbor.Depth.BranchRay
