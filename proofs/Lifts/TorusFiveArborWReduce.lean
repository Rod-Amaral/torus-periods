import TorusFiveArborWOrder
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g:Fin r→Polynomial (ZMod p)} {q h:Polynomial (ZMod p)} {u v:Fin r}


theorem Uses.row (f:Fin r→Poly) (u:Fin r):Uses f (f u):=by
  refine ⟨fun i=>if i=u then 1 else 0,?_⟩
  simp

theorem Uses.zero (f:Fin r→Poly) : Uses f 0:=⟨fun _=>0,by simp⟩

theorem Uses.plus (U:Uses f q) (V:Uses f h) (a:F) : Uses f (q+C a*h) :=by
  obtain ⟨c,rfl⟩:=U
  obtain ⟨d,rfl⟩:=V
  refine ⟨fun i=>c i+a*d i,?_⟩
  simp only [map_add,map_mul,add_mul,mul_sum,←sum_add_distrib,mul_assoc]

theorem Uses.through (U:Uses f q) (V:∀i,Uses g (f i)) : Uses g q:=by
  obtain ⟨c,rfl⟩:=U
  unfold Uses at V
  choose h H using V
  refine ⟨fun j=>∑i,c i*h i j,?_⟩
  simp only [H,map_sum,map_mul,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

def cost (q:Poly) : ℕ := if q=0 then 0 else q.natDegree+1

theorem decrease (U:q≠0) (V:h≠0) (W:q.natDegree=h.natDegree) :
    ∃a:F,cost (q-C a*h)<cost q ∧ (q-C a*h).natDegree≤q.natDegree :=by
  let a:=q.leadingCoeff/h.leadingCoeff
  have B:a≠0:=div_ne_zero (leadingCoeff_ne_zero.mpr U) (leadingCoeff_ne_zero.mpr V)
  have L:C a*h≠0:=mul_ne_zero (C_ne_zero.mpr B) V
  have M:(C a*h).natDegree=q.natDegree:=by
    rw [natDegree_mul (C_ne_zero.mpr B) V,natDegree_C,zero_add,W]
  have D:q.degree=(C a*h).degree:=by rw [degree_eq_natDegree U,degree_eq_natDegree L,M]
  have T:q.leadingCoeff=(C a*h).leadingCoeff:=by
    rw [leadingCoeff_mul,leadingCoeff_C,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr V)]
  have Z:=degree_sub_lt_left D U T
  refine ⟨a,?_,natDegree_le_natDegree Z.le⟩
  rw [cost,cost,ite_eq_right U]
  split
  · omega
  rename_i E
  rw [degree_eq_natDegree E,degree_eq_natDegree U] at Z
  exact Nat.succ_lt_succ (by exact_mod_cast Z)

def Separate (f:Fin r→Poly) := ∀i j,f i≠0 → f j≠0 → (f i).natDegree=(f j).natDegree → i=j

theorem reduce {f:Fin r→Poly} (D:∀i,(f i).natDegree≤d) :
    ∃g:Fin r→Poly,Separate g ∧ (∀i,(g i).natDegree≤d) ∧ ∀i,Uses g (f i) :=by
  by_cases K:Separate f
  · exact ⟨f,K,D,Uses.row f⟩
  unfold Separate at K
  push Not at K
  obtain ⟨i,j,U,V,W,N⟩:=K
  obtain ⟨a,A,B⟩:=decrease U V W
  let h:=Function.update f i (f i-C a*f j)
  have E:h i=f i-C a*f j:=by simp [h]
  have T (l) (L:l≠ i):h l=f l:=by simp [h,L]
  have G (l):(h l).natDegree≤d:=by
    by_cases Q:l=i
    · subst l;rw [E];exact B.trans (D i)
    rw [T _ Q];exact D l
  have R:(∑l,cost (h l))<(∑l,cost (f l)):=by
    apply sum_lt_sum
    · intro l _
      by_cases Q:l=i
      · subst l;rw [E];exact A.le
      rw [T _ Q]
    exact ⟨i,mem_univ _,by rwa [E]⟩
  obtain ⟨g,Z,L,P⟩:=reduce G
  refine ⟨g,Z,L,?_⟩
  intro l
  by_cases Q:l=i
  · subst l
    have :=(P i).plus (P j) a
    rwa [E,T _ N.symm,sub_add_cancel] at this
  rw [←T _ Q];exact P l
termination_by ∑l,cost (f l)
decreasing_by exact R

end
end Torus.Projection.Energy.Wronski
