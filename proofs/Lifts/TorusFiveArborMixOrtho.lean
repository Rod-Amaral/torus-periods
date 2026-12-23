import TorusFiveArborMixTwelve
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

theorem perm {ι:Type} [Fintype ι] {g:ι→ι} (H:Function.Injective g) (f:ι→ℤ):
    ∑i,f (g i)=∑i,f i:=(Equiv.ofBijective g (Finite.injective_iff_bijective.mp H)).sum_comp f

def norm (f:F→ℤ):ℤ:=∑x,(f x)^2

theorem pos (f:F→ℤ):0≤norm f:=sum_nonneg fun _ _=>sq_nonneg _

def both (x y:F) (i:F×F):F×F:=(lin i.1 i.2 x,lin i.1 i.2 y)

theorem one_to_one (N:x≠y):Function.Injective (both x y):=by
  rintro ⟨a,b⟩ ⟨c,d⟩ E
  obtain ⟨U,V⟩:=Prod.mk.inj E
  change a*x+b=c*x+d at U
  change a*y+b=c*y+d at V
  have K:a=c:=by
    apply mul_right_cancel₀ (sub_ne_zero.mpr N)
    linear_combination U-V
  subst c
  exact Prod.ext rfl (add_left_cancel U)

theorem split_sum {g:F×F→ℤ}:∑i,g i=∑x,∑y,g (x,y):=Fintype.sum_prod_type _

theorem orthogonal (H:∑x,f x=0) (x y:F):
    ∑i:F×F,f (lin i.1 i.2 x)*f (lin i.1 i.2 y)=if x=y then p*norm f else 0:=by
  split
  next E=>
    subst y
    rw [split_sum]
    have K (a:F):∑b:F,f (lin a b x)*f (lin a b x)=norm f:=by
      simp only [←pow_two]
      exact perm (g:=fun b=>a*x+b) (fun _ _=>add_left_cancel) (fun t=>(f t)^2)
    simp only [K,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  next N=>
    have E:=perm (one_to_one N) (fun i=>f i.1*f i.2)
    refine E.trans ?_
    rw [split_sum]
    simp [←mul_sum,H]

#print axioms orthogonal

end
end Torus.Mirror.Spin.Mixing
