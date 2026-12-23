import TorusFiveArborBraidFuse
namespace Torus.Pencil.Arbor.Depth.Braid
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

theorem Corner.excess (K:Corner (Wave.matrix (a+2) f) δ (3^(a+2)) i u v w)
    (H:Feasible 3 (a+3) n z) (T:Tint 3 (a+3) (a+2) z f)
    (G:∀l:F,Two (a+1) (f ∘ put l) (δ l)) (U:a+2≤b):
    ∃y<3^(a+3),2*3^(a+2)<waste 3 (a+3) b z y:=by
  obtain ⟨O,Y,Z⟩:=K.dist
  have E:Two (a+1) (f ∘ put i) w:=K.miss ▸ G i
  have H₁:=H.raise_height (Nat.le_succ n)
  have L:=K.route H₁ T G
  obtain ⟨x,X,C₀,B⟩:=reaches (H₁.restrict i) (T.down H.lip i) (E.binary O Y Z) O
    (E.mixed _ Y) K.majority L (by omega)
  refine ⟨_,put_lt i X,over H U (by omega) X B ?_⟩
  intro r R
  obtain ⟨y,Y₁,C₁⟩:=Wave.present_iff.mpr
    ((by positivity:0<3^(a+1)).trans (E.many _ Z))
  have A₁:=le_gap (put_lt i Y₁) (starts T _ (put_lt i X) _ (put_lt i Y₁)) r
  rw [load_step H.lip,crossing_at T Y₁ C₁,K.full _ R,load_step H.lip,crossing_at T X C₀,
    K.side _ R,B.1 _ R] at A₁
  have P₁:Two (a+1) (f ∘ put (i+1)) v:=(K.other (i+1) (by simp)) ▸ G (i+1)
  have V:Wave.matrix (a+2) f (i+1) w<2*3^(a+1):=P₁.sticks Z.symm
  rw [pow_succ',show a+2+1=a+3 by omega] at A₁
  rw [show a+1+2=a+3 by omega]
  omega

theorem unite (H:Feasible 3 (a+3) n z) (T:Tint 3 (a+3) (a+2) z f)
    (G:∀i:F,∃w:F,Two (a+1) (f ∘ put i) w)
    (D:∀x<3^(a+3),waste 3 (a+3) b z x≤2*3^(a+2)) (U:a+2≤b):
    ∃w:F,Two (a+2) f w:=by
  choose δ V using G
  have R:=build H T V
  rcases R.fork with A|⟨i,I,J⟩
  · exact ⟨δ 0,Two.combine (fun l=>A l ▸ V l)⟩
  obtain ⟨u,v,w,K⟩:=R.corner I J
  obtain ⟨x,X,C₀⟩:=K.excess H T V U
  exact (C₀.not_ge (D _ X)).elim

end Torus.Pencil.Arbor.Depth.Braid
