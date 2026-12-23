import TorusFiveArborWaveGap
namespace Torus.Pencil.Arbor.Depth.Wave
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

theorem veto (H:Feasible 3 4 (4+(b+1)) z) (Q:¬Quiet 3 4 z)
    (D:∀x<81,waste 3 4 b z x≤48):False:=by
  have E:Account 3 4 b 2 z (minimumPolicy 3 4 z):=minimum_valid (a:=3) H
    (fun x X=>(D x X).trans (by decide))
  have P₁:=fast_prefix (a:=1) H E Q
  have L (i:F):¬Quiet 3 3 (child z i):=row_live (by decide) H E (by decide) Q P₁.flat i
  have U (i:F):Micro b (child z i) (minimumPolicy 3 3 (child z i)):=by
    have H₁:Feasible 3 3 (3+(b+1)) (child z i):=by
      rw [show 4+(b+1)=3+(b+1)+1 by omega] at H
      exact H.restrict i
    apply micro H₁ (L i)
    intro x X
    have W:=(waste_branch H.lip i 3 b x).trans (D (put i x) (put_lt i (show x<3^3 from X)))
    omega
  obtain ⟨f,T⟩:=P₁.tint
  have S (i:F):∃s:Fin 6,matrix 3 f i=dist s:=(U i).distinct (T.down H.lip i)
  obtain ⟨i,u,w,A,N,M,r,R,l,v,Y,O⟩:=clash S (capacity H T)
  have Z:=U i
  have V:=T.down H.lip i
  have G:=inside H T Z A N M
  obtain ⟨x,X,C₀,K⟩:=Z.greatest V A
  have F₁:=Z.height
  rw [show b+4=2+1+(b+1) by omega] at F₁
  have B:16≤waste 3 3 b (child z i) x:=by
    have A₁:=K.trans (totals (a:=2) (x:=x) F₁)
    norm_num only at A₁
    omega
  have E₁:=bad_gap H T P₁ G X C₀ R Y O
  let c:ℕ×F:=(3,r)
  have B₁:=supported (a:=1) H
  have S₁:({c}:Finset (ℕ×F)) ⊆ Allowed 3 (b+1):=by
    exact singleton_subset_iff.mpr (allowed_iff.mpr ⟨by omega,.inl R⟩)
  have K₁:=waste_add (i:=i) (a:=3) (x:=x) H.lip S₁ (by
    intro w W
    obtain rfl:=mem_singleton.mp W
    exact free_gap (Lip.sub H.lip i) V G X C₀ R)
  rw [sum_singleton] at K₁
  have L₁:=D (put i x) (put_lt i (show x<3^3 from X))
  change gap 4 3 r z (put i x)+3*waste 3 3 b (child z i) x≤waste 3 4 b z (put i x) at K₁
  omega

end Torus.Pencil.Arbor.Depth.Wave
