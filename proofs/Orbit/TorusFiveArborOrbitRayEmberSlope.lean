import TorusFiveArborOrbitRayEmberFrame
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

def pivot (p:Spot q) (m:F):Spot q:=(m,p.2-m*p.1)

def angles (p:Spot q):Finset F:=univ.filter fun m=>clear (pivot p m)

def tangent (p:Spot q):Finset F:=univ.filter fun m=>m^2=4*(m*p.1-p.2)

def hit (p:Spot q) (m:F):Finset F:=univ.filter fun v=>slopeAt p (v,v^2)=m

theorem pivot_home (p:Spot q) (m:F):sits (pivot p m) p:=by
  simp [sits,pivot]

theorem tangent_size (p:Spot q):(tangent p).card≤2:=by
  by_cases C:(tangent p).Nonempty
  · obtain ⟨m,M⟩:=C
    have A:=(mem_filter.mp M).2
    let V:Finset F:={m,4*p.1-m}
    have G:V.card≤2:=(card_insert_le _ _).trans (by simp)
    apply le_trans _ G
    apply card_le_card
    intro r J
    have E:=(mem_filter.mp J).2
    have H:(r-m)*(r-(4*p.1-m))=0:=by linear_combination E-A
    rcases mul_eq_zero.mp H with H|H <;> simp [V,sub_eq_zero.mp H]
  rw [not_nonempty_iff_eq_empty.mp C,card_empty]
  omega

theorem hit_mem (O:outside p) (L:sits (pivot p x) (y,y^2)):y∈hit p x:=by
  have E:p≠(y,y^2):=by intro M;subst p;exact O rfl
  have A:=(pivot_home p x).equal L E
  exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst A⟩

theorem hit_size (O:outside p) (N:x∉angles p) (T:x∉tangent p):2≤(hit p x).card:=by
  have B:¬clear (pivot p x):=fun E=>N (mem_filter.mpr ⟨mem_univ _,E⟩)
  unfold clear at B
  push Not at B
  obtain ⟨v,V⟩:=B
  have R:sits (pivot p x) (x-v,(x-v)^2):=by
    simp only [sits,pivot] at V ⊢
    linear_combination V
  have D:v≠x-v:=by
    intro E
    apply T
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [sits,pivot] at V
    linear_combination -4*V-(x-2*v)*E
  exact one_lt_card.mpr ⟨v,hit_mem O V,x-v,hit_mem O R,D⟩

end
end Torus.Duplex.Dusk
