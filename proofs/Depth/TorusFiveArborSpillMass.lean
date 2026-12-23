import TorusFiveArborStreamClasses
namespace Torus.Pencil.Arbor.Depth.Spill
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}
open Torus.Pencil.Arbor.Depth.Stream

def basic:Finset (ℕ×F):={(0,1),(0,2),(1,1),(1,2)}

theorem basic_cost (g:ℕ→F→ℕ):
    (∑w∈basic,g w.1 w.2)=g 0 1+g 0 2+g 1 1+g 1 2:=by
  unfold basic
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [add_assoc]

theorem basic_allowed (B:1≤b):basic⊆Allowed 3 (b+1):=by
  intro w W
  simp only [basic,mem_insert,mem_singleton] at W
  rcases W with rfl|rfl|rfl|rfl <;> exact allowed_iff.mpr ⟨by omega,.inl (by decide)⟩

theorem cross_eq (L:Lip 3 z) (i:F) (a b x:ℕ):
    (∑w∈Allowed 3 (b+1),cross (a+1) w.1 w.2 z i x)=2*3^(a+1):=by
  have K:=total_eq L (a+1) b (put i x)
  simp_rw [load_step L] at K
  rw [sum_add_distrib,←mul_sum,total_eq (Lip.sub L i)] at K
  rw [pow_succ'] at K ⊢
  linear_combination K

theorem basic_bound (L:Lip 3 z) (i:F) (a x:ℕ):
    (∑w∈basic,cross (a+1) w.1 w.2 z i x)≤2*3^(a+1):=by
  rw [←cross_eq L i a 1 x]
  exact sum_le_sum_of_subset (basic_allowed (by decide))

theorem first_blank (L:Lip 3 z) (P₁:¬Active (root 3 z)) (R:r≠0)
    (i:F) (a x:ℕ):cross a 0 r z i x=0:=by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y _
  apply ite_eq_right
  rintro ⟨N,V⟩
  rw [matchAt,pow_zero,one_mul,show 0+1+0=1 by decide,pow_one,←ZMod.intCast_eq_intCast_iff] at V
  have U:root 3 z l=root 3 z i:=Classical.byContradiction (fun g=>P₁ ⟨l,i,g⟩)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,residue L,U,sub_self,
    ZMod.natCast_zmod_val] at V
  exact mul_ne_zero R (sub_ne_zero.mpr N) V.symm

end Torus.Pencil.Arbor.Depth.Spill
