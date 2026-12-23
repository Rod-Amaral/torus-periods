import TorusFiveArborBranchRayTideTree
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tide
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
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}

open Torus.Pencil.Arbor.Depth.BranchRay.Moment

def Narrow (p d:ℕ) [Fact p.Prime] (r:ZMod p) (z:ℕ→ℤ) (x:ℕ) (V:Finset ℕ):Prop:=
  ∃o:ZMod p,o≠0 ∧ ∀y∈Moment.slice r d x z V,Moment.step p x y=0 ∨ Moment.step p x y=o

theorem jump (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:a+2≤b) (A:x∈V) (G:∀s∈V,(p:ℤ)^1∣(s:ℤ)-x)
    (N:Narrow p d r z x V) (W:w∈U) (M:Meets p d (put r t) z x w (a+2))
    (Y:w'∈U) (M':Meets p d (put r v) z x w' (a+2)) (E:Exact p j ((v:ℤ)-t)) (J:j≤a):
    subsetCount p d (put r t) (j+1) x z V=p*subsetCount p d (put r t) (j+2) x z V:=by
  obtain ⟨o,B,I⟩:=N
  apply peel H P R (by omega) (put_cast _ _) A W (trim M (by omega)) G Y
    (trim M' (by omega:j+1+1≤a+2)) (put_cast _ _) (push E r) B
  intro y K
  obtain ⟨D,E⟩:=mem_filter.mp K
  exact I _ (mem_filter.mpr ⟨D,(Moment.change _ (G y D) (ZMod.natCast_zmod_val r)).mpr
    (trim E (by omega))⟩)

theorem power (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:a+2≤b) (A:x∈V) (G:∀s∈V,(p:ℤ)^1∣(s:ℤ)-x) (N:Narrow p d r z x V)
    (C:p^a<Reciprocal.coverage p (a+2) U):
    ∃q:ℕ,p^(a+1)∣subsetCount p d q 1 x z V:=by
  obtain ⟨Y,B,K,I⟩:=Reciprocal.projected (a:=a+1) (by omega:b+1≥a+1+1)
    (P.hits _ A) (fun _ J _ T _=>P.closed H R J T)
  obtain ⟨t,T,S⟩:=branch B (C.trans_le K)
  obtain ⟨w,W,M⟩:=I t T
  have E (j:ℕ) (J:j≤a+1):subsetCount p d (put r t) 1 x z V=
      p^j*subsetCount p d (put r t) (j+1) x z V:=by
    induction j with
    | zero=>simp
    | succ j ih=>
      obtain ⟨v,V₁,X⟩:=S j (by omega)
      obtain ⟨w',W',M'⟩:=I v V₁
      rw [ih (by omega),jump H P R L A G N W M W' M' X (by omega),pow_succ,mul_assoc]
  exact ⟨put r t,_,E _ le_rfl⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Tide
