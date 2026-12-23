import TorusFiveArborLandingShape
namespace Torus.Pencil.Arbor.Depth.Landing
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
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay
variable {C₀ C₁:F}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

-- Adapted from TorusFiveArborBranchRayPureDuo with one visible direction.
theorem avoid (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀)
    (L:l≠h) (W:Cover z f A r)
    (M:matchAt 3 3 1 r ((pos i l e:ℤ)-pos i h o) (z (pos i l e)-z (pos i h o))):False:=by
  have K:=pos_exact L i e o
  have U:=W _ (pos_lt i h o)
    (S _ (put_lt h o.val_lt)) 1 (by decide) _
    (union_subset (tuft_small i l (E₀ l)) (tuft_small i h (E₀ h))) (by
      intro w W
      rcases mem_union.mp W with W|W
      · obtain ⟨v,T,rfl⟩:=mem_image.mp W
        have E:dot z i l v=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp T).1]
        exact pos_bonus (one_dim G S D N F₂ E) _ K.1 M
      obtain ⟨v,T,rfl⟩:=mem_image.mp W
      have E:dot z i h v=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp T).1]
      exact pos_bonus (one_dim G S D N F₁ E) _ (by simp) (by simp [matchAt]))
  rw [card_union_of_disjoint (tuft_disjoint L i _ _),tuft_size,tuft_size] at U
  exact (by decide:¬2+2≤3^(2+1-(1+1))) U

theorem hit (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀)
    (E:tint 3 4 z (pos i l e)-tint 3 4 z (pos i h o)=r*(l-h)):
    matchAt 3 3 1 r ((pos i l e:ℤ)-pos i h o) (z (pos i l e)-z (pos i h o)):=by
  have P:=one_equal_g G (pos_lt i h o) (S _ (put_lt h o.val_lt))
    (pos_lt i l e) (S _ (put_lt l e.val_lt)) (F₂.trans F₁.symm)
  apply tint_match (d:=3) (j:=1) (U:=((put l e.val:ℤ)-put h o.val)) P (by rw [pos,pos,dx,pow_one])
  simpa only [Nat.reduceAdd,Int.cast_sub,Int.cast_natCast,put_cast] using E

theorem affine (v:F→F) (R:r≠0) (K:∀h l:F,l≠h → v l-v h≠r*(l-h)):
    (∀j:F,v j=v 0) ∨ ∀j:F,v j-v 0= -r*j:=by
  have L:∀a b c r:F,r≠0 → b-a≠r*(1-0) → c-a≠r*(2-0) → c-b≠r*(2-1) →
    (b=a ∧ c=a) ∨ (b-a= -r*1 ∧ c-a= -r*2):=by decide
  rcases L _ _ _ r R (K 0 1 (by decide)) (K 0 2 (by decide)) (K 1 2 (by decide)) with P|P
  · left;intro j
    rcases (show ∀j:F,j=0 ∨ j=1 ∨ j=2 by decide) j with rfl|rfl|rfl
    · rfl
    · exact P.1
    exact P.2
  right;intro j
  rcases (show ∀j:F,j=0 ∨ j=1 ∨ j=2 by decide) j with rfl|rfl|rfl
  · simp
  · exact P.1
  exact P.2

end Torus.Pencil.Arbor.Depth.Landing
