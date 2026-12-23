import TorusFiveArborLensLimit
namespace Torus.Pencil.Arbor.Depth.Reserve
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
open Torus.Pencil.Arbor.Depth.Lens

def spare (m b D:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  ∑ w∈Torus.Tree.Allowed 3 (b+1),gap m (w.1+D) w.2 z x

noncomputable def need (m b D:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ:=Duet.late m b D z x+spare m b D z x

theorem upper (H:Feasible 3 (a+1) n z) (J:n=a+1+(b+D+1)) (X:x<3^(a+1)):
    need (a+1) b D z x≤(2*(b+1)+1)*3^a:=by
  unfold need Duet.late spare
  rw [←sum_add_distrib,show 2*(b+1)+1=(b+1)*(3-1)+1 by omega,
    ←allowed_size (p:=3) (Nat.succ_pos b)]
  apply le_trans (sum_le_card_nsmul _ _ (3^a) _)
  · rw [smul_eq_mul]
  rintro ⟨d,r⟩ W
  obtain ⟨V,Z⟩:=allowed_iff.mp W
  have K (y:ℕ) (Y:y<3^(a+1)):load (a+1) (d+D) r z y≤3^a:=by
    rcases Z with N|N
    · exact load_any H.free Y N
    exact top_limit H.free (by omega) Y _
  have B₁:gap (a+1) (d+D) r z x≤3^a-load (a+1) (d+D) r z x:=
    gap_le (fun y Y _=>by have:=K y Y;omega)
  dsimp only
  have :=K x X
  omega

theorem spare_step (L:Lip 3 z) (i:F) (m b D x:ℕ):
    3*spare m b D (child z i) x≤spare (m+1) b D z (put i x):=by
  unfold spare
  rw [mul_sum]
  exact sum_le_sum (fun w _=>gap_branch L i _ _ _ _)

theorem charge (L:Lip 3 z) (G:Gain (m+1) D z f A)
    (X:x<3^m) (C:f (put i x)=A) (b:ℕ):
    groupSize 3 (m+1) f A+3*need m b D (child z i) x≤
      groupSize 3 m (f ∘ put i) A+need (m+1) b D z (put i x):=by
  have :=late_charge L G.share (i:=i) X C b
  have :=spare_step L i m b D x
  unfold need
  omega
end Torus.Pencil.Arbor.Depth.Reserve
