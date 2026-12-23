import TorusFiveArborOrbitRayJetDegree

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

abbrev Filtered (K:Type) [Field K] (n:ℕ):=↥(restrictTotalDegree Bool K n)
abbrev Domain (n:ℕ):=↥({u:Power|wt u≤n}:Set Power)
abbrev Degrees (n:ℕ):=Σi:Fin (n+1),Fin (i.val+1)

def powers (n:ℕ):Domain n→Degrees n:=fun u=>
  ⟨⟨wt u.1,Nat.lt_succ_iff.mpr u.2⟩,⟨u.1 true,show u.1 true<wt u.1+1 by rw [wt_def];omega⟩⟩

theorem powers_bij (n:ℕ):Function.Bijective (powers n):=by
  constructor
  · intro x y he
    have X:wt x.val=wt y.val:=congrArg (fun u:Degrees n=>u.1.val) he
    have Y:x.val true=y.val true:=congrArg (fun u:Degrees n=>u.2.val) he
    rw [wt_def,wt_def] at X
    apply Subtype.ext
    ext i
    cases i<;>omega
  rintro ⟨a,b⟩
  let v:Power:=Finsupp.equivFunOnFinite.symm (fun i=>if i then b.val else a.val-b.val)
  have V (i):v i=(if i then b.val else a.val-b.val):=by
    exact congrFun ((Finsupp.equivFunOnFinite (α:=Bool) (M:=ℕ)).apply_symm_apply (fun i=>if i then b.val else a.val-b.val)) i
  have E:wt v=a.val:=by
    rw [wt_def,V,V]
    simp
    omega
  have M:wt v≤n:=by omega
  refine ⟨⟨v,M⟩,?_⟩
  unfold powers
  simp only
  have S (i j:Fin (n+1)) (x:Fin (i.val+1)) (y:Fin (j.val+1))
      (D:i.val=j.val) (T:x.val=y.val): (⟨i,x⟩:Degrees n)=⟨j,y⟩:=by
    obtain rfl:=Fin.ext D
    rw [Fin.ext T]
  exact S _ _ _ _ E (by simp [V])

theorem dimension (K:Type) [Field K] (n:ℕ):
    finrank K (Filtered K n)*2=(n+1)*(n+2):=by
  let B:=basisRestrictSupport K ({u:Power|wt u≤n}:Set Power)
  let A:=Equiv.ofBijective _ (powers_bij n)
  let _:Fintype (Domain n):=Fintype.ofEquiv _ A.symm
  have G:finrank K (Filtered K n)=Fintype.card (Degrees n):=
    (finrank_eq_card_basis B).trans (Fintype.card_congr A)
  rw [G,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i=>i),add_mul,sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

theorem hilbert (K:Type) [Field K] (d e n:ℕ):
    finrank K (Filtered K (n+e))+finrank K (Filtered K (n+d))+d*e=
    finrank K (Filtered K (n+d+e))+finrank K (Filtered K n):=by
  apply Nat.eq_of_mul_eq_mul_right (show 0<2 by decide)
  simp only [add_mul _ _ 2,dimension]
  ring

end
end Torus.OrbitRay.Jet
