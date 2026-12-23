import TorusFiveArborBranchRayFloodPort
namespace Torus.Pencil.Arbor.Depth.BranchRay.Flood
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
open Torus.Pencil.Arbor.Depth.Landing (Cover Both affine rep)

-- Generalized from TorusFiveArborLandingAvoid for arbitrary heights.
theorem avoid (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀)
    (L:l≠h) (W:Landing.Cover z f A r)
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

theorem hit (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀)
    (E:tint 3 4 z (pos i l e)-tint 3 4 z (pos i h o)=r*(l-h)):
    matchAt 3 3 1 r ((pos i l e:ℤ)-pos i h o) (z (pos i l e)-z (pos i h o)):=by
  have P:=one_equal_g G (pos_lt i h o) (S _ (put_lt h o.val_lt))
    (pos_lt i l e) (S _ (put_lt l e.val_lt)) (F₂.trans F₁.symm)
  apply tint_match (d:=3) (j:=1) (U:=((put l e.val:ℤ)-put h o.val)) P (by rw [pos,pos,dx,pow_one])
  simpa only [Nat.reduceAdd,Int.cast_sub,Int.cast_natCast,put_cast] using E

-- Generalized from TorusFiveArborLandingWeight for arbitrary heights.
theorem full_slope (G:Port n z f A B) (R:r≠0) (X:x<3^3)
    (Q:∀y∈U, Exact 3 1 ((y:ℤ)-x) ∧ matchAt 3 3 1 r ((y:ℤ)-x) (z y-z x))
    (W:U⊆range (3^3)):U.card≤3:=by
  let g:ℕ→ℕ:=fun y=>wt 3 3 r ((y:ℤ)-x) (z y-z x)
  have D:∑y∈U,g y=∑_y∈U,(3:ℕ):=by
    apply sum_congr rfl
    intro y Y
    obtain ⟨L,P⟩:=Q y Y
    unfold g
    rw [wt_exact r 3 (by decide:1<3) L,ite_eq_left P,pow_one]
  simp only [sum_const,smul_eq_mul] at D
  have K:∑y∈U,g y≤load 3 3 r z x:=sum_le_sum_of_subset W
  have J:=load_any (d:=3) G.good.free X R
  rw [D] at K
  norm_num at J
  omega

theorem agreed (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i h e=U₀):
    tint 3 4 z (pos i h e)=tint 3 4 z (pos i h o):=by
  have K:=one_dim G S D N F₁ F₂
  exact z_tint ((pow_dvd_pow _ (by decide:4≤5)).trans K) K

-- Generalized from TorusFiveArborLandingPairs for arbitrary heights.
theorem matched (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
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

theorem one_duet (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀):
    (3:ℤ)^5∣z (pos i l e)-z (pos i h o):=by
  apply equal_tint (one_equal_g G (pos_lt i h o) (S _ (put_lt h o.val_lt))
    (pos_lt i l e) (S _ (put_lt l e.val_lt)) (F₂.trans F₁.symm))
  rw [agreed G S D N (rep D l) F₂,agreed G S D N (rep D h) F₁,
    matched G S D N l,matched G S D N h]

end Torus.Pencil.Arbor.Depth.BranchRay.Flood
