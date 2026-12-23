import TorusFiveChordSign
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {D Q R:Polynomial (ZMod p)} {u:ℕ}

theorem few_zeros (ne:D≠0) (hd:D.natDegree≤4) :
    (univ.filter (fun x:F=>eval x D=0)).card≤4 := by
  apply le_trans _ hd
  apply card_le_degree_of_subset_roots
  intro x h
  exact (mem_roots ne).mpr (mem_filter.mp h).2

theorem corr_sharp (hd:(Q*R).natDegree≤4) (o:Oblique (Q*R)) (odd:2*m+1=p)
    (hu:1≤u) (size:41*u^2≤p) : (u:ℤ)*corr m Q R≤5*p := by
  let S:=univ.filter (fun x:F=>(eval x (Q*R))^m=1)
  have bd:=stepanov hd o odd hu size S (fun x h=>(mem_filter.mp h).2)
  have sum : corr m Q R + p ≤ (S.card:ℤ)*2 + 4 := by
    have e:=sum_le_sum (s:=univ) (fun x (_:x∈(univ:Finset F))=>
      sign_bound odd (eval x Q) (eval x R))
    simp only [←eval_mul,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,card_univ,
      ZMod.card,mul_one] at e
    apply e.trans
    exact add_le_add le_rfl (by exact_mod_cast few_zeros o.ne hd)
  have w:4*u≤p:=by nlinarith
  zify at bd w
  nlinarith

#print axioms corr_sharp
end
end Torus.Chord
