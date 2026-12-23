import TorusFiveArborBranchRayTideJoint
namespace Torus.Pencil.Arbor.Depth.BranchRay.Wake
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
open Torus.Pencil.Arbor.Depth.BranchRay.Tide

/-- Re-centering a projection on an interior point with the same input
residue. The retained set remembers the input through two digits. -/
noncomputable def kept (p d q j x:ℕ) (z:ℕ→ℤ) (V:Finset ℕ):Finset ℕ:=
  (panel p d q j x z V).filter fun y=>Moment.step p x y=0

theorem mem (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (A:x∈V):
    y∈kept p d q j x z V ↔ y∈V ∧ Meets p d q z x y (j+1) ∧ (p:ℤ)^2∣(y:ℤ)-x:=by
  simp only [kept,panel,mem_filter,and_assoc]
  exact and_congr_right (fun Y=>and_congr_right (fun _=>Tide.select (G x A y Y)))

theorem fibre (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (A:x∈V)
    (Y:y∈kept p d q j x z V):
    (kept p d q j x z V).filter (fun v=>trit p d q j z x v=trit p d q j z x y)
      =kept p d q (j+1) y z V:=by
  obtain ⟨O,M,D⟩:=(mem G A).mp Y
  ext v
  rw [mem_filter,mem G A,mem G O]
  constructor
  · rintro ⟨⟨B,N,E⟩,K⟩
    exact ⟨B,(Tide.detect M N).mp K,by rw [←sub_sub_sub_cancel_right (v:ℤ) y x];exact dvd_sub E D⟩
  rintro ⟨B,F₁,E⟩
  have N:=M.trans (trim F₁ (by omega:j+1≤j+1+1))
  exact ⟨⟨B,N,by rw [←sub_add_sub_cancel (v:ℤ) y x];exact dvd_add E D⟩,
    (Tide.detect M N).mpr F₁⟩

theorem carry (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (A:x∈V)
    (K:∀y∈kept p d q j x z V,c∣subsetCount p d q (j+1) y z V):
    c∣subsetCount p d q j x z V:=by
  change c∣#(kept p d q j x z V)
  rw [card_eq_sum_card_image (trit p d q j z x)]
  apply dvd_sum
  intro u U
  obtain ⟨y,Y,rfl⟩:=mem_image.mp U
  rw [fibre G A Y]
  exact K y Y

end Torus.Pencil.Arbor.Depth.BranchRay.Wake
