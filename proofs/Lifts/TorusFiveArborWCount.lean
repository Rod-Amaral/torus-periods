import TorusFiveArborWBands
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g:Fin r→Polynomial (ZMod p)} {q h:Polynomial (ZMod p)} {u v:Fin r}


theorem distinct_bound {f:Fin (l+1)→Poly} (D:∀i,(f i).natDegree≤d)
    (N:(bands f p).coeff (d+p*l)≠0) (e:F→ℕ)
    (R:∀z:F,(X-C z)^(e z)∣bands f p) :
    (univ.filter fun z:F=>0<e z).card≤d+l:=by
  have B:(bands f 1).coeff (d+1*l)≠0:=by
    rw [band_top D (by decide:0<1)]
    rwa [band_top D (Fact.out (p:=p.Prime)).pos] at N
  have W:bands f 1≠0:=fun M=>B (by rw [M,coeff_zero])
  have S:(univ.filter fun z:F=>0<e z)⊆(bands f 1).roots.toFinset:=by
    intro z Z
    rw [Multiset.mem_toFinset,mem_roots W,IsRoot,←same]
    exact dvd_iff_isRoot.mp ((dvd_pow_self _ (Nat.ne_of_gt (mem_filter.mp Z).2)).trans (R z))
  have J:=band_degree D 1
  rw [one_mul] at J
  exact (card_le_card S).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans J))

theorem rigidity {f:Fin (l+1)→Poly} (D:∀i,(f i).natDegree≤d)
    (N:(bands f p).coeff (d+p*l)≠0) (e:F→ℕ)
    (C₁:∀z:F,e z≤d) (T:(∑z:F,e z)=p*l+d)
    (R:∀z:F,(X-C z)^(e z)∣bands f p) (L:2*d<p) : l=0:=by
  have U:bands f p≠0:=fun H=>N (by rw [H,coeff_zero])
  have H (z:F):e z=rootMultiplicity z (bands f p):=by
    have M:=(le_rootMultiplicity_iff U).mpr (R z)
    by_contra K
    have A:=(sum_lt_sum (s:=univ) (f:=e) (g:=fun z=>rootMultiplicity z (bands f p))
      (fun z _=>(le_rootMultiplicity_iff U).mpr (R z)) ⟨z,mem_univ _,lt_of_le_of_ne M K⟩)
    have :=A.trans_le ((roots_le _).trans (band_degree D p))
    omega
  have X₁:=distinct_bound D N e R
  have B (z:F):e z<p:=lt_of_le_of_lt (C₁ z) (by omega)
  have V:l+1≤d+1:=by
    have I: (∑z:F,e z)≤∑_z:F,d:=sum_le_sum fun z _=>C₁ z
    rw [T,sum_const,card_univ,ZMod.card,smul_eq_mul] at I
    exact Nat.add_le_add_right (Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans I)
      (Fact.out (p:=p.Prime)).pos) _
  have W:=inequality D V (by omega) e (fun z _=>span (f:=f) rfl (R z)
    (fun P=> (B z).not_ge ((le_rootMultiplicity_iff U).mpr P |>.trans_eq (H z).symm)) (B z).le)
  rw [T,Nat.add_sub_cancel] at W
  have A:=W.trans (Nat.add_le_add_left (Nat.mul_le_mul_right l X₁) _)
  nlinarith

end
end Torus.Projection.Energy.Wronski
