import TorusFiveArborBranchRayPureStrike
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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

def bunch (z:ℕ→ℤ) (f:ℕ→F) (A i U:F):Finset ℕ:=
  (range 9).filter fun w=>f (put i w)=A ∧ tint 3 3 z (put i w)=U

theorem bunch_cost (G:Node 2 z f A B) (X:x<9) (C:f (put i x)=A) (N:h≠i)
    (Q:U₀-tint 3 3 z (put i x)=r*(h-i)):
    (bunch z f A h U₀).card≤cross 2 3 r z i x:=by
  have K:mass 3 2 3 z i x r h≤cross 2 3 r z i x:=
    single_le_sum (f:=mass 3 2 3 z i x r) (fun _ _=>Nat.zero_le _) (mem_univ h)
  apply le_trans _ K
  rw [mass,←card_filter]
  apply card_le_card
  intro w W
  obtain ⟨Y,B₁,L⟩:=mem_filter.mp W
  refine mem_filter.mpr ⟨Y,N,?_⟩
  apply tint_match (pre G (put_lt (a:=2) i X) C (put_lt (a:=2) h (mem_range.mp Y)) B₁)
    (by rw [pow_zero,one_mul])
  simpa only [zero_add,L,Int.cast_sub,Int.cast_natCast,put_cast] using Q

theorem small (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (K:h≠i):
    (bunch z f A h U₀).card<6:=by
  let r:=(U₀-V)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr J) (sub_ne_zero.mpr K)
  obtain ⟨v,Y,I,Z⟩:=strike_cost G S D J N X C R
  have Q:=bunch_cost G Y (i:=i) (S _ Y) K (r:=r) (U₀:=U₀)
    (by rw [I];exact (div_mul_cancel₀ _ (sub_ne_zero.mpr K)).symm)
  have L:=G.margin 3 (by decide) (by decide) r R _ (put_lt i Y) (S _ Y)
  rw [load_step G.good.lip] at L
  norm_num at L
  omega

theorem many (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀):
    6≤(bunch z f A i U₀).card:=by
  have K:groupSize 3 2 (tint 3 3 z ∘ put i) U₀≤(bunch z f A i U₀).card:=by
    apply card_le_card
    intro w W
    obtain ⟨Y,C⟩:=mem_filter.mp W
    exact mem_filter.mpr ⟨Y,S _ (mem_range.mp Y),C⟩
  apply le_trans _ K
  rw [row_sum (i:=0) 1 _ _ (by decide:(0:F)≠1),D.size,D.size,D.size]
  simp [count]
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
