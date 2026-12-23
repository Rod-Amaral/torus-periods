import TorusFiveArborTransversalStrict
import TorusFivePrimeCost
namespace Torus.Pencil.Arbor.Depth.Canopy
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
open Torus.PrimeBudget

def Gain : ℕ→ℕ→(ℕ→ℤ)→(ℕ→F)→F→Prop
  | 0,_,_,_,_=>True
  | m+1,D,z,f,A=>PartialPrefix 3 (m+1) D z f A ∧
      ∀i:F,Gain m D (child z i) (f ∘ put i) A

theorem Gain.share (G:Gain (m+1) D z f A):PartialPrefix 3 (m+1) D z f A:=
  G.1

theorem Gain.down (G:Gain (m+1) D z f A) (i:F):Gain m D (child z i) (f ∘ put i) A:=
  G.2 i

theorem of_deep (H:Lip 3 z)
    (G:∀x<3^m,f x=A→DeepAt 3 0 m D z x):Gain m D z f A:=by
  induction m generalizing z f with
  | zero=>trivial
  | succ m ih=>
    refine ⟨?_,?_⟩
    · intro x X C y Y _
      have Q:=G x X C _ X (Nat.ModEq.refl _) _ Y 0 (by decide) (by simp)
      rwa [zero_add] at Q
    intro i
    apply ih (H.sub i)
    intro x X C
    have Q:=G _ (put_lt i X) C
    apply (at_child (a:=0) H i).mp
    intro u U _ v V j J W
    exact Q _ U (by simp [Nat.ModEq, Nat.mod_one]) _ V j (by omega) W
end Torus.Pencil.Arbor.Depth.Canopy
