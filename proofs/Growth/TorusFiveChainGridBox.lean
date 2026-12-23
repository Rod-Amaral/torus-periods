import TorusFiveChainGridHouse
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

def closePair (v:V):Prop :=
  v.1.val%4=0 ∧ v.2.val%8=0 ∧ v.1.val≠0 ∧ (v.1.val%8=0→v.2.val=0)
def outerPair (v:V):Prop :=
  v.1.val%2=0 ∧ v.2.val%4=0 ∧ v.1.val%8≠0 ∧ (v.1.val%4=0→v.2.val%8=0)

instance (v:V) : Decidable (closePair v):=by unfold closePair;infer_instance
instance (v:V) : Decidable (outerPair v):=by unfold outerPair;infer_instance

set_option maxHeartbeats 6000000
theorem close_zero : ∀x:V,closePair x→∀y:V,closePair y ∨ outerPair y→Sixteen.det x y=0:=by
  decide +kernel
theorem close_odd : ∀x:V,closePair x→∀z:V,z.2.val%2=1→
    4*Sixteen.det x z=0 ∧ Sixteen.det x z≠0 ∧ (x.1.val%8≠0→2*Sixteen.det x z=8):=by
  decide +kernel
theorem outer_step : ∀f:V,outerPair f→∀w:V,w.1.val%2=0→w.2.val%4=2→
    4*Sixteen.det w f=0 ∧ Sixteen.det w f≠0:=by decide +kernel
theorem outer_base : ∀w:V,w.2.val%4=2→∀z:V,z.2.val%2=1→
    w.1.val%4=2*(z.1.val%2)→4*Sixteen.det w z=0:=by decide +kernel

theorem cube : ∀a:H,4*a=0→∀b:H,2*b=8→∀c:H,4*c=0→c≠0→∀d:H,4*d=0→d≠0→
    a≠0→a+b≠0→a+c≠0→a+d≠0→a+b+c≠0→a+b+d≠0→a+c+d≠0→a+b+c+d≠0→False:=by
  decide +kernel

theorem box {w x y z f:V} (x0:closePair x) (y0:closePair y) (f0:outerPair f)
    (wx:w.1.val%4=2*(z.1.val%2)) (wy:w.2.val%4=2) (zy:z.2.val%2=1)
    (h:∀a∈[0,x],∀b∈[0,y],∀c∈[0,f],Sixteen.det (w+b-a) (z+c-a)≠0) :
    x.1.val%8=0:=by
  by_contra x8
  have E:(w-z).2.val%2=1:=(by decide +kernel:∀a b:H,a.val%4=2→b.val%2=1→(a-b).val%2=1)
    w.2 z.2 wy zy
  have A:=outer_base w wy z zy wx
  have D:=close_odd x x0 (w-z) E
  have C:=close_odd y y0 z zy
  have F:=outer_step f f0 w (by omega) wy
  have xy:=close_zero x x0 y (.inl y0)
  have xf:=close_zero x x0 f (.inr f0)
  have yf:=close_zero y y0 f (.inr f0)
  apply cube _ A _ (D.2.2 x8) _ C.1 C.2.1 _ F.1 F.2
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · simpa using h 0 (.inl rfl) 0 (.inl rfl) 0 (.inl rfl)
  · convert h x (.inr rfl) 0 (.inl rfl) 0 (.inl rfl) using 1
    simp [Sixteen.det];ring
  · convert h 0 (.inl rfl) y (.inr rfl) 0 (.inl rfl) using 1
    simp [Sixteen.det];ring
  · convert h 0 (.inl rfl) 0 (.inl rfl) f (.inr rfl) using 1
    simp [Sixteen.det];ring
  · convert h x (.inr rfl) y (.inr rfl) 0 (.inl rfl) using 1
    simp [Sixteen.det] at xy ⊢
    linear_combination -xy
  · convert h x (.inr rfl) 0 (.inl rfl) f (.inr rfl) using 1
    simp [Sixteen.det] at xf ⊢
    linear_combination xf
  · convert h 0 (.inl rfl) y (.inr rfl) f (.inr rfl) using 1
    simp [Sixteen.det] at yf ⊢
    linear_combination -yf
  · convert h x (.inr rfl) y (.inr rfl) f (.inr rfl) using 1
    simp [Sixteen.det] at xy xf yf ⊢
    linear_combination -xy+xf-yf

#print axioms box

end Torus.Chain
