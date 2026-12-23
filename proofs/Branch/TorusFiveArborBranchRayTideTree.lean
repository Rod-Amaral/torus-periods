import TorusFiveArborBranchRayTidePeel
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tide
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}

open Torus.Pencil.Arbor.Depth.BranchRay.Moment

def children (a:ℕ) (U:Finset ℕ) (i:F):Finset ℕ:=
  (range (p^a)).filter (fun x=>put i x∈U)

theorem part (L:U⊆range (p^(a+1))) (i:F):
    #((children a U i))=#(U.filter fun x:ℕ=>(x:F)=i):=by
  have E:(children a U i).image (put i)=U.filter (fun x:ℕ=>(x:F)=i):=by
    ext x
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨y,Y,rfl⟩
      exact ⟨(mem_filter.mp Y).2,put_cast _ _⟩
    rintro ⟨X,D⟩
    obtain ⟨l,y,Y,rfl⟩:=breakdown (mem_range.mp (L X))
    rw [put_cast] at D
    subst l
    exact ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,X⟩,rfl⟩
  rw [←E,card_image_of_injective _ (put_injective i)]

theorem pivot (L:U⊆range (p^(a+1))) (Y:p*b<U.card):
    ∃i:F,b<#(children a U i):=by
  by_contra! R
  have W:#U=∑i:F,#(children a U i):=by
    simp_rw [part L]
    simp [sum_card_fiberwise_eq_card_filter]
  have V:∑i:F,#(children a U i)≤∑_:F,b:=sum_le_sum (fun i _=>R i)
  rw [←W,sum_const,card_univ,ZMod.card,smul_eq_mul] at V
  omega

theorem peer (L:U⊆range (p^(a+1))) (Y:p^a<U.card) (_X:x∈U):
    ∃y∈U,Exact p 0 ((y:ℤ)-x):=by
  have P:∃y∈U,(y:F)≠(x:F):=by
    by_contra! V
    have B:=card_filter_le (range (p^a)) (fun v=>put (x:F) v∈U)
    change #(children a U (x:F))≤_ at B
    rw [part L,filter_true_of_mem (fun y Z=>V y Z),card_range] at B
    omega
  obtain ⟨y,M,N⟩:=P
  refine ⟨y,M,by simp,?_⟩
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
  exact N.symm

theorem push (E:Exact p j ((y:ℤ)-x)) (i:F):
    Exact p (j+1) ((put i y:ℤ)-put i x):=by
  have H:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  rw [dx]
  refine ⟨by rw [pow_succ'];exact mul_dvd_mul_left _ E.1,?_⟩
  rw [pow_succ' _ (j+1),mul_dvd_mul_iff_left H]
  exact E.2

theorem branch (L:U⊆range (p^(a+1))) (Y:p^a<U.card):
    ∃x∈U,∀j:ℕ,j≤a→∃y∈U,Exact p j ((y:ℤ)-x):=by
  induction a generalizing U with
  | zero=>
    obtain ⟨x,X⟩:=card_pos.mp (lt_of_le_of_lt (by omega) Y)
    exact ⟨x,X,fun j J=>by rw [show j=0 by omega];exact peer L Y X⟩
  | succ a ih=>
    obtain ⟨i,K⟩:=pivot L (by rw [←pow_succ'];exact Y:p*p^a<#U)
    obtain ⟨x,X,Z⟩:=ih (U:=children (a+1) U i) (filter_subset _ _) K
    have V:put i x∈U:=(mem_filter.mp X).2
    refine ⟨_,V,?_⟩
    rintro (_|j) J
    · exact peer L Y V
    obtain ⟨y,W,T⟩:=Z j (by omega)
    exact ⟨_,(mem_filter.mp W).2,push T i⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Tide
