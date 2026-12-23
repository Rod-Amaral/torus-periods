import TorusFiveArborKeelOld
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.Keel
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w : ℕ} {z g f : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

theorem finish (H:Feasible 3 (a+1) (d+b+2) z) (W:fitted (a+1) (d+1) i z f)
    (L:Lip 3 f) (G:Feasible 3 a b g) (O:a<b) :
    Feasible 3 (a+1) (b+2) (fill i f g) := by
  refine ⟨lipFill L G.lip i,?_⟩
  intro x X y Y u U N M J B
  have E := Torus.Compression.exactFlat B
  rw [Nat.cast_pow,Nat.cast_pow] at E
  rcases oneSide L G.lip (by omega:a+1+2≤b+2) X Y U N M J E with ⟨C,D,T⟩ | ⟨C,D,T⟩
  · exact inserted G X Y U N M J C D T E
  exact stays H W X Y U N M J C D T E

theorem jump (H:Feasible 3 (a+1) (d+b+2) z) (W:fitted (a+1) (d+1) i z f)
    (L:Lip 3 f) (O:a<b) (A:0<a) (P:heightIndex 3 a≤b) :
    heightIndex 3 (a+1)≤b+2 := by
  obtain ⟨g,G⟩:=(feasible_iff A O.le).mpr P
  exact (feasible_iff (by omega:0<a+1) (by omega:a+1≤b+2)).mp ⟨_,finish H W L G O⟩

theorem noPair (H:Feasible 3 4 12 z) (W:fitted 4 4 i z f) (L:Lip 3 f) : False := by
  have U:=jump (a:=3) (b:=7) (d:=3) H W L (by decide) (by decide) Trio.three_cost.le
  have E:=Torus.Pencil.Fuse.Arbor.ternaryLower (A:=4) (by decide)
  change heightIndex 3 4 ≤ 9 at U
  omega

end

end Torus.Pencil.Arbor.Depth.Keel
