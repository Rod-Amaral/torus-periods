import TorusFiveArborReciprocalFull
namespace Torus.Pencil.Arbor.Depth.Reciprocal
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

def row (m:ℕ) (i:F):Finset ℕ:=(range (p^m)).image (put i)

def painted (m:ℕ) (l:F) (f:ℕ→F) (u:F):Finset ℕ:=(row m l).filter (fun w=>f w=u)

theorem row_mem :x∈row a i ↔ x<p^(a+1) ∧ (x:F)=i:=by
  constructor
  · intro X
    obtain ⟨y,Y,rfl⟩:=mem_image.mp X
    exact ⟨put_lt i (mem_range.mp Y),put_cast i y⟩
  rintro ⟨X,P⟩
  obtain ⟨l,y,Y,rfl⟩:=breakdown X
  rw [put_cast] at P
  subst i
  exact mem_image.mpr ⟨_,mem_range.mpr Y,rfl⟩

theorem facing (T:Tint p (a+1) d z f) (S:Solid p a (f ∘ put i) v₁)
    (I:i≠l) (K:v₂-v₁=r*(l-i)):
    Facing p (a+1) d r z (row a i) (painted a l f v₂):=by
  constructor
  · exact fun _ X=>(row_mem.mp X).1
  · exact fun _ X=>(row_mem.mp (mem_filter.mp X).1).1
  · have L:Function.Injective (put i):=by
      intro x y E
      simpa only [put_div] using congrArg (fun w:ℕ=>w/p) E
    rw [row,card_image_of_injective _ L,card_range,Nat.add_sub_cancel]
  intro x X w W
  obtain ⟨y,Y,rfl⟩:=mem_image.mp X
  obtain ⟨W₁,W₂⟩:=mem_filter.mp W
  obtain ⟨x,X,rfl⟩:=mem_image.mp W₁
  exact Sector.aim T (mem_range.mp X) (mem_range.mp Y) W₂ (S _ (mem_range.mp Y)) K I

theorem color_bound (T:Tint p (j+(a+1)) d z f)
    (S:Solid p (j+a) (f ∘ put i) v₁) (I:i≠l) (K:v₂-v₁=r*(l-i))
    (H:Free p (j+(a+1)) n z) (R:r≠0) (B:Block p j (a+1) σ z g) (J:0<j)
    (X:x<p^(a+1)) (Y:(σ x:F)=i):
    coverage p (a+1) (painted (j+a) l f v₂)+load (a+1) d r g x≤p^a:=
  (facing (a:=j+a) T S I K).bound (j:=j) (a:=a) H R B J X (row_mem.mpr ⟨B.bound _ X,Y⟩)

end Torus.Pencil.Arbor.Depth.Reciprocal
