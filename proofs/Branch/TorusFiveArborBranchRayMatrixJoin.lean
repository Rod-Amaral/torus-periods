import TorusFiveArborBranchRayMatrixAgree
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}

theorem focus (K:Sector.Shield p (m+1) t D z φ α₁) (H:Lip p z) (I:ZMod p):
    Sector.Shield p m t D (child z I) (φ ∘ put I) α₁:=by
  intro d E W r R x X C j J U S V
  have P:U.image (put I)⊆range (p^(m+1)):=by
    intro w Z
    obtain ⟨y,Y,rfl⟩:=mem_image.mp Z
    exact mem_range.mpr (put_lt _ (mem_range.mp (S Y)))
  rw [←card_image_of_injective U (put_injective I),
    show m-(j+1)=m+1-(j+1+1) by omega]
  apply K d E W r R _ (put_lt I X) C (j+1) (by omega) _ P
  intro w Z
  obtain ⟨y,Y,rfl⟩:=mem_image.mp Z
  exact Sector.transfer H I (V _ Y)

theorem cohere (M:Sector.Shield 3 (m+1) t D z f A) (H:Lip 3 z)
    (Z:∀l:F,PartialPrefix 3 m d (child z l) (f ∘ put l) A)
    (P:PartialPrefix 3 (m+1) d z f A)
    (G:∀i l:F,3^m<groupSize 3 m (f ∘ put i) A+groupSize 3 m (f ∘ put l) A)
    (K:t<d) (V:d<D):PartialPrefix 3 (m+1) (d+1) z f A:=by
  intro x X C y Y E
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨l,v,W,rfl⟩:=breakdown Y
  by_cases L:l=i
  · subst l
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ (Z i _ U C _ W E)
  by_contra N
  obtain ⟨r,R,Q⟩:=Halves.slope P L U W C E N
  apply (G i l).not_ge
  rw [←band_card,←band_card,←card_union_of_disjoint (band_sep L)]
  have I:=union_subset (band_subset (m:=m) (φ:=f) i A) (band_subset (φ:=f) l A)
  apply M d K V r R _ (put_lt i U) C 0 (Nat.zero_lt_succ _) _ I
  intro w T
  refine ⟨by simp,?_⟩
  rcases mem_union.mp T with T|T
  · exact band_slope H (Z i) le_rfl U C (by simp [matchAt]) _ T
  exact band_slope H (Z l) le_rfl W E Q _ T

theorem Clan.shield (G:Clan z f A B i l x) (t:F):
    Sector.Shield 3 3 3 6 (child z i) (next z i) t:=by
  intro d K W r R y Y _
  exact focus G.node.shield G.node.good.lip i d K W r R _ Y (G.all _ Y)

theorem Clan.agreed (G:Clan z f A B i l x) (h t:F):
    PartialPrefix 3 2 4 (base z i h) (lowerg z i h) t:=by
  intro y Y C w W E
  exact equal_tint (((G.color.down G.good.lip h).diff Y W).mp (C.trans E.symm))
    (G.same Y C W E)

theorem Clan.whole (G:Clan z f A B i l x) (K:∀h:F,5≤num z i h U₀):
    PartialPrefix 3 3 5 (child z i) (next z i) U₀:=by
  apply cohere (G.shield U₀) G.good.lip (fun h=>G.agreed h U₀) (agree_digit G.color U₀) _
    (by decide) (by decide)
  intro j k
  have E:5≤groupSize 3 2 (next z i ∘ put j) U₀:=K j
  have E₁:5≤groupSize 3 2 (next z i ∘ put k) U₀:=K k
  norm_num;omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
