import TorusFiveArborQuotaUpper
namespace Torus.Pencil.Arbor.Depth.Quota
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
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Quorum
variable {L:F→Quorum.Poll} {D:Quorum.Poll} {c g₁ g₂:ℕ} {U V:Finset ℕ} {o₁ o₂:ℕ}
open Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Reserve

theorem Bill.limit (G:Bill d 4 f u z p) (L:133≤N) (J:N≤298)
    (Q:N+3*p≤1215+groupSize 3 5 f u):
    groupSize 3 5 f u≤119 ∧ N+5*groupSize 3 5 f u+16*solidCount 4 f u≤810:=by
  have E:groupSize 3 5 f u≤243:=group_le
  have V:groupSize 3 5 f u≤119:=by
    by_contra! R
    have H:=row_cap ⟨_,Nat.lt_succ_of_le E⟩ R
    simp only at H
    have D:=G.cost (by norm_num only;omega)
    norm_num only at D
    omega
  refine ⟨V,?_⟩
  by_cases P:0<solidCount 4 f u
  · by_cases S:p≤316+groupSize 3 5 f u
    · have :=G.first_row P S
      omega
    have H:=triples 4 f u
    norm_num only at H
    omega
  by_cases S:103≤groupSize 3 5 f u
  · have K:=row_plain ⟨_,Nat.lt_succ_of_le V⟩ S
    simp only at K
    have D:=G.cost (by norm_num only;omega)
    norm_num only at D
    omega
  omega

theorem each (H:Feasible 3 6 (6+(1+d+1)) z) (G:Gain 6 d z f u):groupSize 3 6 f u≤298:=
  Canopy.limit (b:=1) H rfl G (by decide)

theorem upper (H:Feasible 3 6 (6+(1+d+1)) z) (G:∀u:F,Gain 6 d z f u) (i u:F):
    groupSize 3 5 (f ∘ put i) u≤119 ∧ groupSize 3 6 f u+
      5*groupSize 3 5 (f ∘ put i) u+16*solidCount 4 (f ∘ put i) u≤810:=by
  obtain ⟨v,w,I,J,K⟩:∃v w:F,u≠v ∧ u≠w ∧ v≠w:=
    (by decide:∀u:F,∃v w:F,u≠v ∧ u≠w ∧ v≠w) u
  have D:=Wave.balance f 6
  rw [Braid.row _ I J K] at D
  have :=each H (G v)
  have :=each H (G w)
  have N:=each H (G u)
  have P:133≤groupSize 3 6 f u:=by omega
  by_cases Y:0<groupSize 3 5 (f ∘ put i) u
  · have R:Bill d 5 f u z 1215:=⟨H,G u,fun _ X _=>Reserve.upper (b:=1) (D:=d) H rfl X⟩
    obtain ⟨q,G₁,V⟩:=R.row (i:=i) Y
    rw [add_comm _ 1215] at V
    exact G₁.limit P N V
  have W:=triples 4 (f ∘ put i) u
  norm_num only at W
  constructor <;> omega

end Torus.Pencil.Arbor.Depth.Quota
