import TorusFiveCosetDecode
namespace Torus.Paired.Braid
open Finset Tall Shear Torus.Dyadic
open scoped Classical
variable {a p n:ℕ} [Fact p.Prime] (B:Board a p n)

variable {f:Idx a p→Point}

def address (a p:ℕ) (f:Idx a p→Point) (i:Idx a p) : Slot (a+1) × ZMod p :=
  (key (a+1) (f i),col p (f i))

theorem Fixed.all (h:Fixed a p f) : Function.Bijective (address a p f) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Slot,Idx,W,ZMod.card,mul_assoc]⟩
  intro i j e
  exact (h i j (congrArg Prod.fst e)).2 (congrArg Prod.snd e)

theorem Fixed.copy (h:Fixed a p f) (i:Idx a p) (r:ZMod p) :
    ∃ j, key (a+1) (f j)=key (a+1) (f i) ∧ low p (f j)=low p (f i) ∧ col p (f j)=r := by
  obtain ⟨j,e⟩:=h.all.2 (key (a+1) (f i),r)
  have k:key (a+1) (f j)=key (a+1) (f i) := congrArg Prod.fst e
  exact ⟨j,k,(h j i k).1,congrArg Prod.snd e⟩

omit [Fact p.Prime] in
theorem Fixed.sufficient (h:Fixed a p f) (ok:∀ g,Admits a p f g) : Independent a p f := by
  intro g i j l ij il jl x y z L
  obtain ⟨w,W,Hw⟩:=ok g
  let S:= {t:Idx a p//col p (f t)=g (low p (f t))}
  let F:S→Point:=fun t=>f t.val
  have inj:Function.Injective (key (a+1) ∘ F):=by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ e
    obtain ⟨a,b⟩:=h u v e
    exact Subtype.ext (b (by rw [hu,hv,a]))
  have C:=fit (by omega:0<a+1) inj W (fun t=>Hw t.val t.property)
  unfold H at L
  rw [show a+1+a=2*(a+1)-1 by omega] at L
  exact C ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ (fun e=>ij (congrArg Subtype.val e))
    (fun e=>il (congrArg Subtype.val e)) (fun e=>jl (congrArg Subtype.val e)) L

#print axioms Fixed.all
#print axioms Fixed.sufficient
end Torus.Paired.Braid
