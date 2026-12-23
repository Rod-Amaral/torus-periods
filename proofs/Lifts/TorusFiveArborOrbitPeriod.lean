import TorusFiveArborOrbitArc
import TorusFiveArborNineTimes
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

namespace Last
open Torus.Square
variable {T:ℕ→ZMod 3} {P₀:Finset ℕ}

theorem criterion (D:0<d) (H:Lip 3 z):
    (∃w,Low 3 a d z w ∧ Feasible 3 (a+1) (a+1+(d+1)) w) ↔
      Base 3 a d z ∧ Legal 3 a d z ∧ Solve 3 a d z:=by
  constructor
  · rintro ⟨w,P,F⟩
    exact ⟨forced P F,required (by decide) P F,demands (by decide) P F⟩
  rintro ⟨E,A,T,I,L⟩
  exact ⟨_,keep _ _ _ _,works D H E A I L⟩

def Prefix (a d:ℕ) (z:ℕ→ℤ):Prop:=
  Lip 3 z ∧ Base 3 a d z ∧ Legal 3 a d z ∧ Solve 3 a d z

theorem exists_iff (a:ℕ) (D:0<d):
    (∃w,Feasible 3 (a+1) (a+1+(d+1)) w) ↔ ∃z,Prefix a d z:=by
  constructor
  · rintro ⟨w,F⟩
    exact ⟨w,F.lip,(criterion D F.lip).mp ⟨w,fun _ _=>Int.ModEq.refl _,F⟩⟩
  rintro ⟨z,H,K⟩
  obtain ⟨w,_,F⟩:=(criterion D H).mpr K
  exact ⟨w,F⟩

theorem at_height (a:ℕ) (D:0<d):
    heightIndex 3 (a+1)≤a+1+(d+1) ↔ ∃z,Prefix a d z:=by
  rw [←exists_iff a D,feasible_iff (by omega:0<a+1) (by omega:a+1≤a+1+(d+1))]

theorem width729 : exactFormula 729=4782969 ↔ ∃z,Prefix 5 7 z:=
  Torus.Pencil.Fuse.Arbor.criterion729.trans (exists_iff 5 (by decide:0<7))

theorem larger729 : exactFormula 729=14348907 ↔ ∀z,¬Prefix 5 7 z:=by
  rw [←not_exists,←width729]
  rcases Torus.Pencil.Fuse.Arbor.periods729 with H|H <;> rw [H] <;> decide

end Last

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
