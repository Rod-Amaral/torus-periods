import TorusFiveArborTrineThin
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

def Aligned (m D:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop:=∀A:F,PartialPrefix 3 m D z f A

theorem Node.missing (S:Node a (t+1) D c (n+1) z f)
    (P:Aligned (a+t+3) D z f)
    (W:∀l:F,Rich (a+t+2) (2*q) (f ∘ put l))
    (V:∀l:F,cost c*high (a+t+2) t D (child z l)≤q)
    (U:Absent (a+t+2) t D (child z i) (f ∘ put i) A):
    ∃B:F,A≠B ∧ ∀l:F,l≠i→Absent (a+t+2) t D (child z l) (f ∘ put l) B:=by
  obtain ⟨B,N,M⟩:=(W i).other A
  refine ⟨B,N,?_⟩
  intro l L H
  have K:=(S.down W i).stable_few N U (S.carry (P B) L H)
    ((W i).less ((V i).trans (by omega)))
  exact M.not_ge (K.trans (V i))

theorem Node.all_witness (S:Node a (t+1) D c (n+1) z f)
    (P:Aligned (a+t+3) D z f)
    (W:∀l:F,Rich (a+t+2) (2*q) (f ∘ put l))
    (V:∀l:F,cost c*high (a+t+2) t D (child z l)≤q)
    (i A:F):Witness (a+t+2) t D (child z i) (f ∘ put i) A:=by
  by_contra Z
  obtain ⟨B,_,K⟩:=S.missing P W V Z
  have I:i+1≠i:=by simp
  obtain ⟨C,N,H⟩:=S.missing P W V (K _ I)
  have L:i+2≠i:=(show ∀i:F,i+2≠i by decide) i
  have J:i+2≠i+1:=(show ∀i:F,i+2≠i+1 by decide) i
  have M:=low_threshold ((W (i+2)).less ((V (i+2)).trans (by omega)))
  exact N ((S.down W (i+2)).unique (M.less (by omega)) (K _ L) (H _ J))

theorem big_cost (c q:ℕ):q≤2*(cost c*q):=by
  have :=Nat.mul_le_mul_right q (cost_ge c)
  omega
end Torus.Pencil.Arbor.Depth.Trine
