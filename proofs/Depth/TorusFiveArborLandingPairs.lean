import TorusFiveArborLandingWeight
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

theorem matched (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (N:U₀≠V) (j:F):tint 3 4 z (pos i j (E₀ j+1))=tint 3 4 z (main i E₀):=by
  obtain ⟨r,R,W⟩:=G.angle
  let v:F→F:=fun a=>tint 3 4 z (pos i a (E₀ a+1))
  have K (a b:F) (L:b≠a):v b-v a≠r*(b-a):=by
    intro Y
    exact avoid G S D N (rep D a) (rep D b) L W (hit G S (rep D a) (rep D b) Y)
  rcases affine v R K with Z|Z
  · exact Z j
  have P (a:F) (L:a≠0) (w:ℕ) (Y:w∈tuft i a (E₀ a)):
      Exact 3 1 ((w:ℤ)-main i E₀) ∧ matchAt 3 3 1 (-r)
        ((w:ℤ)-main i E₀) (z w-z (main i E₀)):=by
    obtain ⟨b,B₁,rfl⟩:=mem_image.mp Y
    have H:dot z i a b=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp B₁).1]
    refine ⟨pos_exact L _ _ _,hit G S (rep D 0) H ?_⟩
    rw [agreed G S D N (rep D a) H,sub_zero]
    exact Z a
  have Q:=full_slope G (neg_ne_zero.mpr R) (pos_lt i 0 (E₀ 0+1))
    (U:=tuft i 1 (E₀ 1) ∪ tuft i 2 (E₀ 2))
    (fun w Y=>(mem_union.mp Y).elim (P 1 (by decide) w) (P 2 (by decide) w))
    (union_subset (tuft_small _ _ _) (tuft_small _ _ _))
  rw [card_union_of_disjoint (tuft_disjoint (by decide:(1:F)≠2) i _ _),tuft_size,tuft_size] at Q
  omega

theorem one_duet (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀):
    (3:ℤ)^5∣z (pos i l e)-z (pos i h o):=by
  apply equal_tint (one_equal_g G (pos_lt i h o) (S _ (put_lt h o.val_lt))
    (pos_lt i l e) (S _ (put_lt l e.val_lt)) (F₂.trans F₁.symm))
  rw [agreed G S D N (rep D l) F₂,agreed G S D N (rep D h) F₁,
    matched G S D N l,matched G S D N h]

end Torus.Pencil.Arbor.Depth.Landing
