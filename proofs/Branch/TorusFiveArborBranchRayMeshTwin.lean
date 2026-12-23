import TorusFiveArborBranchRayMeshKinds
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}

def total3 (f:F→ℕ):ℕ:=f 0+f 1+f 2

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem twin_table : ∀u v w d:F,∀s t:Bool,let a:=kind u v s
    let b:=kind w d t
    (∀u v:F,u≠v → a u+b v≤27) → 24≤total3 (ceiling a b) → ∀j:F, a j=b j ∧ ceiling a b j=a j:=by decide +kernel

theorem rest (G:Clan z f A B i l x) (Y:Solid 3 3 (f ∘ put h) A) (N:h≠i)
    (L:h≠l) (M:78≤groupSize 3 4 f A):
    24≤groupSize 3 3 (f ∘ put l) A:=by
  let s:=l-i
  have K:s≠0:=sub_ne_zero.mpr G.ne
  have J:i+s=l:=by simp [s]
  have H:i-s=h:=(show ∀i l h:F,l≠i → h≠i → h≠l → i-(l-i)=h by decide) i l h G.ne N L
  rw [row_sum (i:=i) 3 _ _ K.symm,J,H,full_size G.all,full_size Y] at M
  norm_num at M
  omega

theorem twins (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i)
    (M:78≤groupSize 3 4 f A):
    cells z f A i=cells z f A h ∧ ∀j:F,cells z f A l j≤cells z f A i j:=by
  have P:=rest G G'.all N G'.ne.symm M
  rw [←cells_total z] at P
  have K:=bound G.node G.ne.symm G'.ne.symm N.symm
  obtain ⟨u,v,s,H⟩:=kinds G
  obtain ⟨w,d,t,J⟩:=kinds G'
  have D (a b:F) (C:a≠b):cells z f A i a+cells z f A h b≤27:=by
    obtain ⟨w,W,Z⟩:=(show ∀a b:F,∃w:F,w≠a ∧ w≠b by decide) a b
    exact (Nat.le_add_right _ _).trans (line G.node N G.ne G'.ne.symm C.symm W Z.symm)
  rw [H,J] at K D ⊢
  have V:=twin_table u v w d s t D (P.trans (Nat.add_le_add (Nat.add_le_add (K 0) (K 1)) (K 2)))
  exact ⟨funext (fun j=>(V j).1),fun j=>(K j).trans (V j).2.le⟩

theorem weak (G:Clan z f A B i l x) (N:h≠i)
    (D:Rows54 (Matrix.next z i) U₀ V E₀) (K:∀j:F,4≤num z i j V):
    cells z f A h U₀<15:=by
  let r:=(U₀-V)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr D.diff) (sub_ne_zero.mpr N)
  have E:U₀-V=r*(h-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm
  obtain ⟨v,Y,I,Z⟩:=strike54 G D K R
  change tint 3 4 z (put i v)=V at I
  have Q:=one_cost G.node Y (i:=i) (G.all _ Y) N (r:=r) (U₀:=U₀)
    (by rw [I];exact E)
  have L:=G.node.margin 4 (by decide) (by decide) r R _ (put_lt i Y) (G.all _ Y)
  rw [load_step G.node.good.lip] at L
  norm_num at L
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
