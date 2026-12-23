import TorusFiveArborPassageLine
namespace Torus.Pencil.Arbor.Depth.Passage
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f g : ℕ → ZMod p}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Flow
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Jetty
local notation "F" => ZMod 3
variable {M:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.Duet
variable {c e₀ h₀:F}

def Vary (z:ℕ→ℤ) (f:ℕ→F) (i A:F):Prop:=
  ∀v:ℤ,∃l:F,l≠i ∧ ∃y<3^5,f (put l y)=A ∧ ¬(3:ℤ)^6∣z (put l y)-v

theorem extra {f g:ℕ→F} {i A:F}
    (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (W:Vary z f i A) (B:F):RoomAt 3 4 5 (child z i) g B:=by
  by_cases M:∃x<3^5,g x=B
  · obtain ⟨x,X,C⟩:=M
    obtain ⟨l,I,y,Y,D,E⟩:=W (z (put i x))
    have L:f (put i x)=f (put l y):=(S _ X).trans D.symm
    exact line H (agree_digit Q B) I X C Y ⟨(T.diff (put_lt i X) (put_lt l Y)).mp L,E⟩
  exact ⟨1,one_ne_zero,fun x X C=>False.elim (M ⟨x,X,C⟩)⟩

theorem site {f g:ℕ→F} {i A:F}
    (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (W:Vary z f i A) (l:F):
    Layer 3 3 6 (child (child z i) l) (g ∘ put l):=by
  have K:=H.restrict i
  have P:=prefix_tint T
  have R (B:F):OpenLevels 3 4 4 6 (child z i) g B:=by
    intro d L J
    rw [show d=5 by omega]
    exact extra H T S Q W B
  exact ⟨K.restrict l,Q.down K.lip l,fee H P (prefix_tint Q) l,
    fun B=>(R B).step K Q ((fresh H P Q).away l B),rfl⟩

end Torus.Pencil.Arbor.Depth.Passage
