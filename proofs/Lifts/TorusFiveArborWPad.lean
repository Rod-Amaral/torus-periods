import TorusFiveArborWReduce
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g:Fin r→Polynomial (ZMod p)} {q h:Polynomial (ZMod p)} {u v:Fin r}


theorem pad {f:Fin r→Poly} (R:r≤d+1) (D:∀i,(f i).natDegree≤d) (S:Separate f) :
    ∃g:Fin r→Poly,Function.Injective (fun i=>(g i).natDegree) ∧ (∀i,g i≠0) ∧
       (∀i,(g i).natDegree≤d) ∧ ∀i,Uses g (f i) :=by
  by_cases K:∀i,f i≠0
  · exact ⟨f,fun {i j}=>S i j (K i) (K j),K,D,Uses.row f⟩
  push Not at K
  obtain ⟨i,I⟩:=K
  have B:((univ.erase i).image fun j=>(f j).natDegree).card < (range (d+1)).card:=by
    apply card_image_le.trans_lt
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,card_range]
    omega
  obtain ⟨n,N,A⟩:=exists_mem_notMem_of_card_lt_card B
  let h:=Function.update f i (X^n)
  have E:h i=X^n:=by simp [h]
  have T (l) (L:l≠ i):h l=f l:=by simp [h,L]
  have Y (l) (L:l≠ i):(h l).natDegree≠(h i).natDegree:=by
    rw [T _ L,E,natDegree_X_pow]
    exact fun U=>A (mem_image.mpr ⟨l,mem_erase.mpr ⟨L,mem_univ _⟩,U⟩)
  have Z:Separate h:=by
    intro x y P Q H
    by_cases M:x=i
    · subst x;exact (Classical.byContradiction fun L=>Y y (Ne.symm L) H.symm)
    by_cases L:y=i
    · subst y;exact False.elim (Y _ M H)
    rw [T _ M] at P H
    rw [T _ L] at Q H
    exact S _ _ P Q H
  have G (l):(h l).natDegree≤d:=by
    by_cases Q:l=i
    · subst l;rw [E,natDegree_X_pow];exact Nat.lt_succ_iff.mp (mem_range.mp N)
    rw [T _ Q];exact D l
  have U:(univ.filter fun l=>h l=0) ⊂ (univ.filter fun l=>f l=0) :=by
    constructor
    · intro l L
      obtain ⟨A,B⟩:=mem_filter.mp L
      by_cases W:l=i
      · subst l;exact mem_filter.mpr ⟨A,I⟩
      exact mem_filter.mpr ⟨A,by rwa [T l W] at B⟩
    intro L
    exact pow_ne_zero n (X_ne_zero (R:=F)) (E.symm.trans (mem_filter.mp
      (L (mem_filter.mpr ⟨mem_univ _,I⟩))).2)
  obtain ⟨g,B,C,H,P⟩:=pad R G Z
  refine ⟨g,B,C,H,?_⟩
  intro l
  by_cases Q:l=i
  · subst l;rw [I];exact Uses.zero _
  rw [←T _ Q];exact P l
termination_by (univ.filter fun l=>f l=0).card
decreasing_by exact card_lt_card U

theorem inequality (D:∀i,(f i).natDegree≤d) (R:r≤d+1) (P:d<p) (e:F→ℕ)
    (H:∀z:F,0<e z → ∃g:Poly,Uses f g ∧ g≠0 ∧ (X-C z)^(e z)∣g) :
    (∑z:F,e z)+r*(r-1)≤r*d+(univ.filter fun z:F=>0<e z).card*(r-1):=by
  obtain ⟨g,S,T,U⟩:=reduce D
  obtain ⟨h,J,K,L,M⟩:=pad R T S
  obtain ⟨A,B⟩:=bound h L J K P
  have Q:=account A e (by
    intro z Z
    obtain ⟨v,V,W,T⟩:=H z Z
    exact ⟨v,(V.through U).through M,W,T⟩)
  omega

end
end Torus.Projection.Energy.Wronski
