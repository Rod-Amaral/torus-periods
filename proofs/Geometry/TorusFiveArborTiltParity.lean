import TorusFiveArborTiltClone
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

theorem Split.doubleBound [Fintype ι] (hp:p.Prime) (ha:0<a) (ab:a≤b)
    (H:Cap (p^a) (p^b) f) (S:Split p a f univ):
    ∃k,Fintype.card ι≤2*k ∧ 2*k≤tau (p^a) (p^b):=by
  let _:Fact p.Prime:=⟨hp⟩
  obtain ⟨u,U⟩:=S
  let Y:=univ.filter fun i=>u i=true
  let N:=univ.filter fun i=>u i≠true
  have E:Y.card+N.card=Fintype.card ι:=
    (card_filter_add_card_filter_not (s:=univ) (fun i=>u i=true)).trans card_univ
  suffices ∃V:Finset ι,Fintype.card ι≤2*V.card ∧ ∀i∈V,∀j∈V,u i=u j by
    obtain ⟨V,Z,M⟩:=this
    refine ⟨V.card,Z,?_⟩
    rw [←Fintype.card_coe]
    have K:Cap (p^a) (p^b) (fun i:V=>f i):=fun i j l ij il jl=>
      H _ _ _ (fun h=>ij (Subtype.ext h)) (fun h=>il (Subtype.ext h)) (fun h=>jl (Subtype.ext h))
    exact clone ha ab K (fun i j h=>U _ (mem_univ _) _ (mem_univ _)
      (fun e=>h (Subtype.ext e)) (M _ i.2 _ j.2))
  by_cases X:Fintype.card ι≤2*Y.card
  · exact ⟨Y,X,fun _ hi _ hj=>(mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩
  refine ⟨N,by omega,?_⟩
  intro i hi j hj
  have hi':u i≠true:=(mem_filter.mp hi).2
  have hj':u j≠true:=(mem_filter.mp hj).2
  simp only [Bool.not_eq_true] at hi' hj'
  exact hi'.trans hj'.symm

theorem nearEvenPower (hp:p.Prime) (ha:0<a)
    (big:4*p^a<2*tau (p^a) (p^b)+p):Even (tau (p^a) (p^b)):=by
  have hm:=Nat.pow_pos hp.pos (n:=a)
  have hn:=Nat.pow_pos hp.pos (n:=b)
  have ab:a≤b:=by
    by_contra! h
    have X:=Nat.pow_le_pow_right hp.pos (show b+1≤a by omega)
    rw [pow_succ'] at X
    have P:p≤p^a:=Nat.le_self_pow ha.ne' p
    have Y:=swapBound hm hn
    have R:=Nat.mul_le_mul_right (p^b) hp.two_le
    omega
  obtain ⟨f,H⟩:=tau_spec hm hn
  obtain ⟨k,X,Y⟩:=(splitNear hp (fromCap hm H) (by simpa using big)).doubleBound hp ha ab H
  rw [Fintype.card_fin] at X
  exact ⟨k,by omega⟩

/-- At every height, if fewer than p/2 points are missing, the maximum
    at a prime power has to be even. -/
theorem nearEven (hp:p.Prime) (ha:0<a) (hn:0<n)
    (small:2*(2*p^a-tau (p^a) n)<p):Even (tau (p^a) n):=by
  rw [primaryOnly hp a hn] at small ⊢
  exact nearEvenPower hp ha (by omega)

#print axioms nearEven

end Near

end Torus.Projection
