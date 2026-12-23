import TorusFiveArborBranchRayPureInside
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

theorem pos_eq (i l h r e:F):pos i l h=pos i r e ↔ l=r ∧ h=e:=by
  constructor
  · intro E
    have H:=put_injective i E
    have C:=congrArg (fun x:ℕ=>(x:F)) H
    simp only [put_cast] at C
    subst r
    exact ⟨rfl,ZMod.val_injective 3 (put_injective l H)⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem pos_exact (N:h≠l) (i o e:F):Exact 3 1 ((pos i h o:ℤ)-pos i l e):=by
  refine ⟨?_,fun W=>N ((pos_iff i h o l e).mp W)⟩
  rw [pos,pos,dx,pow_one]
  exact dvd_mul_right _ _

def tuft (i j k:F):Finset ℕ:=(univ.erase k).image (pos i j)

theorem tuft_size (i j k:F):(tuft i j k).card=2:=by
  have K:Function.Injective (pos i j):=fun _ _ H=>((pos_eq _ _ _ _ _).mp H).2
  simp [tuft,card_image_of_injective _ K,card_erase_of_mem,ZMod.card]

theorem tuft_disjoint (N:h≠l) (i o e:F):Disjoint (tuft i h o) (tuft i l e):=by
  apply disjoint_left.mpr
  intro w W Y
  obtain ⟨u,_,rfl⟩:=mem_image.mp W
  obtain ⟨v,_,E⟩:=mem_image.mp Y
  exact N (((pos_eq _ _ _ _ _).mp E).1.symm)

theorem tuft_small (i j k:F):tuft i j k⊆range (3^3):=by
  intro w W
  obtain ⟨u,_,rfl⟩:=mem_image.mp W
  exact mem_range.mpr (pos_lt _ _ _)

theorem pos_bonus (J:(3:ℤ)^5∣z (pos i h o)-z (pos i h e)) (x:ℕ)
    (L:(3:ℤ)^1∣(pos i h e:ℤ)-x)
    (M:matchAt 3 3 1 r ((pos i h e:ℤ)-x) (z (pos i h e)-z x)):
    (3:ℤ)^1∣(pos i h o:ℤ)-x ∧ matchAt 3 3 1 r ((pos i h o:ℤ)-x) (z (pos i h o)-z x):=by
  have K:=(pos_iff i h o h e).mpr rfl
  have V:matchAt 3 3 1 r ((pos i h o:ℤ)-pos i h e) (z (pos i h o)-z (pos i h e)):=by
    rw [matchAt,Int.modEq_iff_dvd]
    apply dvd_sub _ J
    rw [show 5=3+2 by decide,pow_add,mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right K _)
  rw [←sub_add_sub_cancel (pos i h o:ℤ) (pos i h e) x,
    ←sub_add_sub_cancel (z (pos i h o)) (z (pos i h e)) (z x)]
  refine ⟨dvd_add ((pow_dvd_pow _ (by decide:1≤2)).trans K) L,?_⟩
  rw [matchAt,mul_add]
  exact Int.ModEq.add V M

theorem duet (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i l e=U₀):
    (3:ℤ)^5∣z (pos i l e)-z (pos i h o):=by
  by_cases L:l=h
  · subst l;exact dim G S D N F₁ F₂
  have K:=pos_exact L i e o
  have P:=equal_g G (pos_lt i h o) (S _ (put_lt h o.val_lt))
    (pos_lt i l e) (S _ (put_lt l e.val_lt)) (F₂.trans F₁.symm)
  by_contra J
  obtain ⟨r,R,M⟩:=sign (d:=3) K P J
  have U:=G.shield 3 (by decide) (by decide) r R _ (pos_lt i h o)
    (S _ (put_lt h o.val_lt)) 1 (by decide) _
    (union_subset (tuft_small i l (E₀ l)) (tuft_small i h (E₀ h))) (by
      intro w W
      rcases mem_union.mp W with W|W
      · obtain ⟨v,T,rfl⟩:=mem_image.mp W
        have E:dot z i l v=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp T).1]
        exact pos_bonus (dim G S D N F₂ E) _ K.1 M
      obtain ⟨v,T,rfl⟩:=mem_image.mp W
      have E:dot z i h v=U₀:=by rw [D.value,ite_eq_right (mem_erase.mp T).1]
      exact pos_bonus (dim G S D N F₁ E) _ (by simp) (by simp [matchAt]))
  rw [card_union_of_disjoint (tuft_disjoint L i _ _),tuft_size,tuft_size] at U
  exact (by decide:¬2+2≤3^(2+1-(1+1))) U
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
