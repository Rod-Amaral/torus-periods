import TorusFiveArborBranchRayGain
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

def Leaning (k:ℕ) (A:F):ℕ→(ℕ→F)→Prop
  | 0,f=>3^k≤groupSize 3 (k+1) f A ∧ groupSize 3 (k+1) f A≤2*3^k
  | t+1,f=>(∀i:F,Leaning k A t (f ∘ put i)) ∧
    ∃i:F,3^(k+t+1)+3^k≤2*groupSize 3 (k+t+1) (f ∘ put i) A

theorem Leaning.down (G:Leaning k A (t+1) f) (i:F):Leaning k A t (f ∘ put i):=
  G.1 i

theorem sum3 (g:F→ℕ):∑i:F,g i=g 0+g 1+g 2:=by
  rw [show (univ:Finset (ZMod 3))={0,1,2} by decide]
  simp only [sum_insert (by decide:(0:F)∉({1,2}:Finset (ZMod 3))),
    sum_insert (by decide:(1:F)∉({2}:Finset (ZMod 3))),sum_singleton,add_assoc]

theorem Leaning.lower (G:Leaning k A t f):
    3^(k+t+1)≤2*groupSize 3 (k+t+1) f A+3^k:=by
  induction t generalizing f with
  | zero=>
    rw [add_zero,pow_succ']
    have E:=G.1;omega
  | succ t ih=>
    have H₀:=ih (G.down 0)
    have H₁:=ih (G.down 1)
    have H₂:=ih (G.down 2)
    rw [←add_assoc k t 1,sizes,sum3,pow_succ' 3 (k+t+1)]
    obtain ⟨i,I⟩:=G.2
    rcases (show ∀i:F,i=0 ∨ i=1 ∨ i=2 by decide) i with rfl|rfl|rfl <;> omega

theorem Leaning.full (G:Leaning k A (t+1) f):
    3^(k+t+1)<groupSize 3 (k+t+2) f A:=by
  have K:3^k<3^(k+t+1):=Nat.pow_lt_pow_right (by decide) (by omega)
  change 3^(k+t+1)<groupSize 3 (k+t+1+1) f A
  have L:=G.lower
  rw [←add_assoc k t 1,pow_succ' 3 (k+t+1)] at L
  omega

theorem leaning_size (G:∀l:F,Leaning k A t (f ∘ put l)):
    3^(k+t+2)≤2*groupSize 3 (k+t+2) f A+3*3^k:=by
  rw [sizes,sum3,pow_succ' 3 (k+t+1)]
  have :=(G 0).lower
  have :=(G 1).lower
  have :=(G 2).lower
  omega
end Torus.Pencil.Arbor.Depth.BranchRay
