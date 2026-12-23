import TorusFiveArborSpillOnly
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

theorem entered (H:Feasible 3 (a+1) n z)
    (Q:Quiet 3 (a+1) z) (W:¬Quiet 3 (a+1) (Torus.Tree.cut 3 (a+1) z))
    (R:r≠0) (B:1≤d) (V:Prefix 3 (a+1) d z):
    ∃x<3^(a+1),0<load (a+1) d r z x:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  let w:=Torus.Tree.cut 3 (a+1) z
  have P₁:Prefix 3 (a+1) d w:=by
    intro x X y Y
    have T:=V _ X _ Y
    rw [pow_succ',cut_diff H.lip Q X Y] at T
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp T
  have H₁:Feasible 3 (a+1) n w:=(H.raise_height (Nat.le_succ n)).cut Q
  by_contra! L
  have Z (x:ℕ) (X:x<3^(a+1)):load (a+1) d r w x=0:=by
    rw [←shift_load H.lip Q d r X]
    exact Nat.eq_zero_of_le_zero (L x X)
  apply W
  cases d with
  | zero=>exact spare H₁.lip (limited H₁.free) R (fun x X=>by rw [Z x X];positivity)
  | succ d=>exact prefix_quiet H₁.lip P₁ Z

theorem external (H:Feasible 3 (a+3) n z) (R:r≠0)
    (G:Quiet 3 (a+1) (node z i j₀))
    (W:¬Quiet 3 (a+1) (Torus.Tree.cut 3 (a+1) (node z i j₀)))
    (B:1≤d) (V:Prefix 3 (a+1) d (node z i j₀)):
    ∃x<3^(a+1),cross (a+2) d r z i (put j₀ x)<3^(a+2):=by
  have H₁:=((H.raise_height (Nat.le_add_right n 2)).restrict i).restrict j₀
  obtain ⟨x,X,Y⟩:=entered H₁ G W R B V
  have K:=load_any (d:=d) H.free (put_lt i (put_lt j₀ X)) R
  rw [load_step H.lip,load_step (Lip.sub H.lip i)] at K
  refine ⟨x,X,?_⟩
  omega

end Torus.Pencil.Arbor.Depth.Spill
