import TorusFiveArborMeanBuild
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

def Solve (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∃F,coherent p a d z F ∧ System p a d z F

theorem demands (O:2<p) (P:Low p a d z w) (H:Feasible p (a+1) (a+1+(d+1)) w):
    Solve p a d z:=by
  obtain ⟨_,V,W⟩:=checks P H
  exact ⟨_,avg_constant _ _ _ _ _,(collapse P V).mp (centers_required O P W)⟩

theorem same_system (H:System p a d z F) (R:∀i<p^(a+1),G i=F i):System p a d z G:=by
  intro i j o e S K
  rw [linear,R _ K.left,R _ K.mid,R _ K.right]
  exact H _ _ _ _ _ K

theorem recover (D:0<d) (H:Lip 3 z) (E:Base 3 a d z) (C:Screen.Check 3 a d z)
    {T:ℕ→ZMod 3} (I:coherent 3 a d z T) (A:System 3 a d z T):
    Feasible 3 (a+1) (a+1+(d+1)) (assembly a d z T) ∧ Short 3 (a+1) (d+1) (assembly a d z T):=by
  have P:=preserved a d z T
  have V:=avoid I C.2.2
  exact (ternary P (compatible D H a T)).mpr
    ⟨E,C,separated I,V,(collapse P V).mpr (same_system A (fun _ X=>average I C.2.1 X))⟩

theorem exact_repair (D:0<d) (H:Lip 3 z):
    Possible 3 a d z ↔ Base 3 a d z ∧ Screen.Check 3 a d z ∧ Solve 3 a d z:=by
  constructor
  · rintro ⟨w,P,F,T⟩
    exact ⟨forced P F,((ternary P F.lip).mp ⟨F,T⟩).2.1,demands (by decide) P F⟩
  rintro ⟨E,C,T,I,A⟩
  exact ⟨_,preserved _ _ _ _,recover D H E C I A⟩

theorem conditional (D:0<d) (H:Feasible 3 (a+1+k) n z)
    (Q:∀i<3^(a+1),∃u<3^(a+1+k),i≡u [MOD 3^(a+1)] ∧ w i=z u)
    (J:Lip 3 w) (V:Enough 3 (a+1) k z w (fun _=>d-1)):
    Possible 3 a d w ↔ Screen.Check 3 a d w ∧ Solve 3 a d w:=by
  rw [exact_repair D J,and_iff_right (basic D (Prune.obstruction H Q V))]

theorem selected (D:0<d) (H:Feasible 3 (a+1+k) n z)
    (V:Popular 3 (a+1) k z (Screen.pick 3 a k d z) (fun _=>d-1)):
    let u:=Screen.pick 3 a k d z
    Possible 3 a d u ↔ Screen.Check 3 a d u ∧ Solve 3 a d u:=
  conditional D H (fun _ X=>(Screen.chosen X).1) (Screen.picked _ _ _ H.lip) V.enough

theorem at729 (H:Feasible 3 6 14 z)
    (V:Popular 3 5 1 z (Screen.pick 3 4 1 6 z) (fun _=>5))
    (C:Screen.Check 3 4 6 (Screen.pick 3 4 1 6 z))
    (A:Solve 3 4 6 (Screen.pick 3 4 1 6 z)):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨w,_,P,T⟩:=(selected (a:=4) (k:=1) (d:=6) (by decide) H V).mpr ⟨C,A⟩
  have B:Block 3 5 12:=⟨6,rfl,w,P,T⟩
  obtain ⟨_,F,_,L⟩:=(block_iff (d:=6)).mp B
  exact shorter729 F L

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
