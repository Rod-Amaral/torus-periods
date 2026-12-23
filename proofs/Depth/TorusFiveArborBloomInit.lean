import TorusFiveArborBloomNumbers
namespace Torus.Pencil.Arbor.Depth.Bloom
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
open Torus.Pencil.Arbor.Depth.Chord

theorem scale_free (G:Quorum.Scale 1 D) (Z:∀u:F,solidCount 0 f u=0):Numbers 1 D (solidCount 0 f):=by
  refine ⟨G.mass,?_,G.small,G.room,fun u=>by rw [Z];exact Nat.zero_le _,
    fun u v w I J K Q R _=>(G.few u v w I J K Q R).2⟩
  rw [G.total,sum_eq_zero (fun u _=>Z u),add_zero]

def same (u:F):Quorum.Poll:=
  ⟨fun v=>if v=u then 1 else 0,fun v=>if v=u then 1 else 0⟩

theorem same_stats (S:Solid 3 1 f u):Stats 0 f (same u):=by
  have E (v:F):solidCount 0 f v=if v=u then 1 else 0:=by
    simp only [solidCount]
    have K:Solid 3 1 f v ↔ v=u:=
      ⟨fun T=>(T 0 (by decide)).symm.trans (S 0 (by decide)),by rintro rfl;exact S⟩
    simp [K]
  constructor
  · constructor
    · simp [same]
    · simp [same,E]
    · exact fun _=>le_rfl
    · intro w
      simp only [same]
      split <;> decide
    · intro w
      rw [E]
      exact le_rfl
    intro i l _ X _ _ P Q
    simp only [same] at P Q
    split_ifs at P Q <;> grind
  · intro v
    simp only [same]
    split
    · subst v
      exact one_pack (x:=0) ⟨by decide,S _ (by decide),fun _=>
        ⟨1,by decide,S _ (by decide),by decide,by simp⟩⟩
    exact empty_pack
  · intro v
    simp only [same]
    split
    · subst v
      exact one_pack (x:=0) ⟨by decide,S _ (by decide),by simp⟩
    exact empty_pack
  intro v
  have H (x:ℕ) (X:x∈range (3^1)):f x=u:=S x (mem_range.mp X)
  rw [groupSize,filter_congr (fun x X=>show f x=v ↔ u=v by rw [H x X]),E]
  by_cases K:v=u
  · subst v;simp [same]
  simp [same,K,Ne.symm K]

theorem initial (H:Feasible 3 1 n z) (T:Tint 3 1 0 z f):∃D:Quorum.Poll,Stats 0 f D:=by
  by_cases Q:ConstantClass 1 0 f
  · obtain ⟨x,_,S⟩:=Q
    exact ⟨_,same_stats (u:=f x) (fun y Y=>S _ Y (by simp))⟩
  obtain ⟨D,G⟩:=Quorum.start H T Q
  have Z (u:F):solidCount 0 f u=0:=by
    rw [solidCount]
    split
    · rename_i S
      exact (Q ⟨0,by decide,fun y Y _=>(S y Y).trans (S _ (by decide)).symm⟩).elim
    rfl
  exact ⟨D,scale_free G.scale Z,G.win,G.seen,fun u=>by rw [Z,add_zero];exact G.count u⟩

end Torus.Pencil.Arbor.Depth.Bloom
