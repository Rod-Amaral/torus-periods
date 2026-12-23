import TorusFiveArborBranchRayComplete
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

theorem extra (Q:3^k<groupSize 3 (k+1) f A) (y:ℕ):
    ∃v<3^(k+1),f v=A ∧ ¬(3:ℤ)∣(v:ℤ)-y:=by
  by_contra! L
  apply Q.not_ge
  have K:=Torus.Tree.residue_size (p:=3) (a:=k+1) (j:=1) (by omega) y
  rw [Nat.add_sub_cancel] at K
  rw [←K]
  apply card_le_card
  intro v V
  obtain ⟨V,C⟩:=mem_filter.mp V
  exact mem_filter.mpr ⟨V,by simpa using L _ (mem_range.mp V) C⟩

theorem transfer_output (P:(3:ℤ)^(d+2)∣z v-z y)
    (Q:fits 3 2 d q ((v:ℤ)-x) (z y-z x)):fits 3 2 d q ((v:ℤ)-x) (z v-z x):=by
  have H:z y≡z v [ZMOD (3:ℤ)^(d+2)]:=Int.modEq_iff_dvd.mpr P
  rw [fits,add_comm 2] at Q ⊢
  exact (H.symm.sub_right _).trans Q

theorem avoid_pair (G:Rich (k+2) t D z f A) (K:t<d) (V:d<D)
    (X:x<3^(k+2)) (C:f x=A) (Y:y<3^(k+2)) (W:v<3^(k+2)) (R:r≠0)
    (L:¬(3:ℤ)∣(y:ℤ)-x) (M:(3:ℤ)∣(v:ℤ)-y) (N:¬(3:ℤ)^2∣(v:ℤ)-y)
    (P:(3:ℤ)^(d+2)∣z v-z y) (E:Complete k d z x)
    (H:matchAt 3 d 0 r ((y:ℤ)-x) (z y-z x)):False:=by
  obtain ⟨q,q',U,U',N',B₁,B₂⟩:=G d K V r R x X C
  have J:¬(3:ℤ)∣(v:ℤ)-x:=by
    intro I
    apply L
    simpa using dvd_sub I M
  have K₁:(3:ℤ)∣((v:ℤ)-x)-((y:ℤ)-x):=by simpa using M
  have K₂:¬(3:ℤ)^2∣((v:ℤ)-x)-((y:ℤ)-x):=by simpa using N
  rcases choices R U U' N' L K₁ K₂ H with T|T|T|T
  · exact E.avoid Y L B₁ T
  · exact E.avoid Y L B₂ T
  · exact E.avoid W J B₁ (transfer_output P T)
  exact E.avoid W J B₂ (transfer_output P T)
end Torus.Pencil.Arbor.Depth.BranchRay
