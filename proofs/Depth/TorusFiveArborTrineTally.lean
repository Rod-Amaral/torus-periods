import TorusFiveArborTrineReset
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

theorem tally (s w h:F→ℕ) (H:∀i:F,h i≤s i)
    (restart₁:∀i l:F,l≠i→4*q<h i→h i≤4*(s l+w l)+12*w i)
    (pass₁:∀i l:F,l≠i→4*q<h i→2*q<s l→(∀k:F,q<s k)→h i≤4*q+12*w i):
    ∑i:F,h i≤12*q+12*∑i:F,w i:=by
  by_contra! R
  obtain ⟨i,I⟩:∃i:F,4*q+12*w i<h i:=by
    by_contra! G
    have :=sum_le_sum (s:=univ) (fun u _=>G u)
    rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,←mul_sum] at this
    omega
  have K:=H i
  by_cases M:∀u:F,q<s u
  · have V (l:F) (L:l≠i):s l≤2*q:=le_of_not_gt (fun Y=>I.not_ge (pass₁ i l L (by omega) Y M))
    have Z:=row_upper h (i:=i) (fun l L=>(H l).trans (V l L))
    have L:i+1≠i:=by simp
    have P:=restart₁ i _ L (by omega)
    have U:=V _ L
    have T:w (i+1)+w i≤∑u:F,w u:=by
      have :=sum_le_sum_of_subset (f:=w) (subset_univ ({i+1,i}:Finset (ZMod 3)))
      rwa [sum_pair L] at this
    omega
  push Not at M
  obtain ⟨l,L⟩:=M
  have B (u:F) (N:u∈univ.erase l):h u≤4*(q+w l)+12*w u:=by
    by_cases Y:4*q<h u
    · have :=restart₁ u l (mem_erase.mp N).1.symm Y
      omega
    omega
  have P:=sum_le_sum B
  rw [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul,←mul_sum] at P
  rw [←add_sum_erase _ h (mem_univ l),←add_sum_erase _ w (mem_univ l)] at R
  have :=H l
  omega

def noise (m:ℕ) (f:ℕ→F) (A B:F):ℕ:=
  ((range (3^m)).filter fun x=>f x≠A ∧ f x≠B).card

theorem noise_step (m:ℕ) (f:ℕ→F) (A B:F):
    noise (m+1) f A B=∑i:F,noise m (f ∘ put i) A B:=by
  unfold noise
  simp only [card_filter]
  rw [sum_digits];rfl

theorem noise_away:away 3 m f B≤groupSize 3 m f A+noise m f A B:=by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x X
  obtain ⟨Y,C⟩:=mem_filter.mp X
  by_cases K:f x=A
  · exact mem_union_left _ (mem_filter.mpr ⟨Y,K⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨Y,K,C⟩)
end Torus.Pencil.Arbor.Depth.Trine
