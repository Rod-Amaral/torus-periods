import TorusFiveArborSpillMain
namespace Torus.Pencil.Arbor.Depth.Trail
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

open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.Reserve

def Path (k D:ℕ):ℕ→(ℕ→ℤ)→(ℕ→F)→F→Prop
  | 0,z,f,A=>Gain k D z f A
  | t+1,z,f,A=>
      PartialPrefix 3 (k+t+1) D z f A ∧
      ∃i:F,groupSize 3 (k+t+1) f A≤3*groupSize 3 (k+t) (f ∘ put i) A ∧
        groupSize 3 (k+t) (f ∘ put i) A≤groupSize 3 (k+t+1) f A ∧
        Path k D t (child z i) (f ∘ put i) A

theorem Path.share (G:Path k D (t+1) z f A):PartialPrefix 3 (k+t+1) D z f A:=G.1

theorem of_gain (G:Gain (k+t) D z f A):Path k D t z f A:=by
  induction t generalizing z f with
  | zero=>exact G
  | succ t ih=>
    rw [←add_assoc k t 1] at G
    obtain ⟨i,I,M⟩:=fullest (k+t) f A
    exact ⟨G.share,i,I,M,ih (G.down i)⟩

def MaxRow (m:ℕ) (f:ℕ→F) (A i:F):Prop:=
  ∀l:F,groupSize 3 m (f ∘ put l) A≤groupSize 3 m (f ∘ put i) A

theorem max_row (m:ℕ) (f:ℕ→F) (A:F):∃i:F,MaxRow m f A i:=by
  obtain ⟨i,_,M⟩:=exists_max_image (univ:Finset (ZMod 3))
    (fun l=>groupSize 3 m (f ∘ put l) A) univ_nonempty
  exact ⟨i,fun l=>M l (mem_univ _)⟩

theorem MaxRow.range (G:MaxRow m f A i):
    groupSize 3 (m+1) f A≤3*groupSize 3 m (f ∘ put i) A ∧
    groupSize 3 m (f ∘ put i) A≤groupSize 3 (m+1) f A:=by
  rw [row_sum (i:=i) _ f A (by decide:(0:F)≠1)]
  have:=G (i+1)
  have:=G (i-1)
  omega

theorem MaxRow.high (G:MaxRow m f A i) (M:3^(m+1)<2*groupSize 3 (m+1) f A):
    3^m<2*groupSize 3 m (f ∘ put i) A:=by
  have:=G.range.1
  rw [pow_succ'] at M
  omega

theorem MaxRow.equal (G:MaxRow m f A i)
    (Q:3*groupSize 3 m (f ∘ put i) A≤groupSize 3 (m+1) f A) (l:F):
    MaxRow m f A l:=by
  rw [row_sum (i:=l) _ f A (by decide:(0:F)≠1)] at Q
  intro o
  have:=G (l+1)
  have:=G (l-1)
  exact (G o).trans (by omega)

end Torus.Pencil.Arbor.Depth.Trail
