import TorusFiveArborBranchRayTideUniform
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tide
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}

open Torus.Pencil.Arbor.Depth.BranchRay.Moment

noncomputable def subsetCount (p d q j x:ℕ) (z:ℕ→ℤ) (V:Finset ℕ):ℕ:=
  #((panel p d q j x z V).filter fun y=>Moment.step p x y=0)

theorem peel (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:j+1≤b) (D:(q:F)=r) (A:x∈V) (W:w∈U) (M:Meets p d q z x w (j+1))
    (G:∀s∈V,(p:ℤ)^1∣(s:ℤ)-x)
    (W':w'∈U) (M':Meets p d q' z x w' (j+1)) (D':(q':F)=r)
    (E:Exact p j ((q':ℤ)-q)) (N:o≠0)
    (Y:∀y∈panel p d q j x z V,Moment.step p x y=0 ∨ Moment.step p x y=o):
    subsetCount p d q j x z V=p*subsetCount p d q (j+1) x z V:=by
  obtain ⟨t,T⟩:=E.1
  have B:(t:F)≠0:=by
    intro K
    apply E.2
    rw [T,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp K)
  have J:panel p d q j x z V=panel p d q' j x z V:=by
    apply filter_congr
    intro y X
    exact ⟨fun Q=>Sheaf.alter Q (G y X) E.1 (by omega),fun Q=>Sheaf.alter Q (G y X)
      (by rw [←neg_sub (q':ℤ),dvd_neg];exact E.1) (show j+1=1+j by omega)⟩
  have C (u:F):#((panel p d q j x z V).filter fun y=>
      trit p d q j z x y-(t:F)*Moment.step p x y=u)=p^(b+1-(j+2)):=by
    rw [←Tide.uniform H P R L D' A W' M' G u,←J]
    apply congrArg Finset.card
    apply filter_congr
    intro y X
    rw [Tide.affine (G _ (mem_filter.mp X).1) (mem_filter.mp X).2 T]
  unfold subsetCount
  rw [rotate Y N B (Tide.uniform H P R L D A W M G) C]
  congr 2
  unfold panel
  rw [filter_filter,filter_filter]
  apply filter_congr
  intro y _
  exact ⟨fun ⟨D,E,V⟩=>⟨(zero D).mp V,E⟩,fun ⟨D,E⟩=>
    let L:=trim D (by omega:j+1≤j+2)
    ⟨L,E,(zero L).mpr D⟩⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Tide
