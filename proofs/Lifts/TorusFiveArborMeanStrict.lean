import TorusFiveArborMeanWitness
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

namespace Example
open Torus.Compression.Pivot.Rows.Sample
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 5000

theorem voted (X:x<9):Votes 3 2 1 5 table x (root x):=by
  have B:∀i:Fin 9,3<2*Torus.Compression.Pivot.Majority.Rays.Local.count 3 2 1 5 table i.val (root i.val):=by decide +kernel
  exact B ⟨_,X⟩

theorem no_vote (X:x<9):¬Votes 3 2 1 6 table x U:=by
  intro V
  have B:∀i:Fin 9,∀j:Fin 27,¬3<2*Torus.Compression.Pivot.Majority.Rays.Local.count
      3 2 1 6 table i.val (table j.val):=by decide +kernel
  obtain ⟨j,Y,_,G⟩:=V.real X
  exact B ⟨_,X⟩ ⟨_,Y⟩ (V.change G)

theorem unstable:¬Prune.Auto 3 2 1 6 table:=by
  intro H
  obtain ⟨w,c,_,V,T,_⟩:=Prune.automatic_iff.mp H
  have C (i:ℕ) (X:i<9):c i≤5:=by
    by_contra G
    exact no_vote X ((V _ X).lower (by omega:6≤c i))
  have P:Preserve 3 2 w root c:=by
    intro i X
    exact ((voted X).lower (C i X)).agree (V _ X)
  have L:Line (3^2) (3^(2+(5+1))) (pt 3 root 0) (pt 3 root 1) (pt 3 root 3):=
    ⟨1,3,1,2187,by decide,by decide,by decide,by decide⟩
  apply T.change P 0 (by decide) 1 (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  exact lowerLine L (Nat.succ_le_succ ((min_le_left _ _).trans (C 0 (by decide))))

theorem row:Row 3 1 6 root 0 1 2 0 1:=
  ⟨by decide,by decide,by decide,by unfold Same;decide,by unfold Same;decide,by unfold Same;decide,
    by decide,by decide,by unfold Same;decide,by unfold Meet;decide,by unfold Meet;decide⟩

theorem fails:¬Screen.Pass 3 1 1 6 table:=by
  intro H
  obtain ⟨w,V,_⟩:=(Screen.canonical (by decide:0<6)).mp H
  have B:Low 3 1 6 root w:=by
    intro i X
    exact ((V i X).lower (Screen.baseline _ _ _ _ _)).agree (voted X)
  have D:=row.replace B
  have E:Screen.Busy 3 1 6 w 0:=
    ⟨1,1,D.mid,2,D.right,D.xy,D.xo,D.yo,D.first,D.second⟩
  exact no_vote (by decide:0<9) ((V 0 D.left).lower (Screen.top E))

theorem strict:Feasible 3 3 11 table ∧ (∀i<9,Votes 3 2 1 5 table i (root i)) ∧
    (∀x<9,∀v:ℤ,¬Votes 3 2 1 6 table x v) ∧ ¬Prune.Auto 3 2 1 6 table ∧
    ¬Screen.Pass 3 1 1 6 table ∧ Solve 3 1 6 root ∧ Possible 3 1 6 root:=
  ⟨feasible,fun _ X=>voted X,fun _ X _=>no_vote X,unstable,fails,solvable,repaired⟩

end Example

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
