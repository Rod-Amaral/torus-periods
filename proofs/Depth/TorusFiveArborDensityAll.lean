import TorusFiveArborDensitySupport
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

theorem footprint (O:2<p) (J:0<a) (H:Feasible p (a+1+d+1) n z)
    (T:Tint p (a+1+d+1) (d+1) z f)
    (K:n≤heightIndex p (a+1)+2*(d+1)) (R:ρ≠0):
    p+1<2*#((range (p^(a+1+d+1))).image (projected f ρ)):=
  support O _ (projected_bound O J H T K R)

theorem every {g:ℕ→ZMod 3} {s:ZMod 3} (J:4≤a+1)
    (H:Feasible 3 (a+1+d+1) (2*(a+1+d+1)+2) z)
    (T:Tint 3 (a+1+d+1) (d+1) z g) (R:s≠0) (B:ZMod 3):
    ∃x<3^(a+1+d+1),g x=B+s*x:=by
  have E:=footprint (by decide) (by omega) H T
    (by have:=Fuse.Arbor.ternaryLower J;omega) R
  let S:Finset (ZMod 3):=(range (3^(a+1+d+1))).image (projected g s)
  have V:3+1<2*#S:=E
  have W:S=univ:=eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,ZMod.card];omega)
  obtain ⟨x,X,C⟩:=mem_image.mp (show B∈S by rw [W];exact mem_univ _)
  exact ⟨x,mem_range.mp X,sub_eq_iff_eq_add.mp C⟩

end Torus.Pencil.Arbor.Depth.Density
