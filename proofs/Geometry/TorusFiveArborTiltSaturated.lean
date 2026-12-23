import TorusFiveArborTiltEvery
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

open Transversal Strips
variable [Fintype ι] {s:ℕ}

/-- A saturated projection can be tested using every congruence-preserving
    choice of a column, even when the retained grid is below full size. -/
theorem saturatedTest (hr:0<r) (hm:0<m) (co:(r*s).Coprime (m*n))
    (cap:Cap (r*m) (s*n) f) (size:Fintype.card ι=m*tau r s):
    AffineTest m (tau r s) f univ:=by
  let _:NeZero m:=⟨hm.ne'⟩
  have count (t w:ZMod m):(panel f t w).card=tau r s:=by
    have le (u) (_:u∈(univ:Finset (ZMod m))) : (panel f t u).card ≤ tau r s := by
      let e := (equivFin (panel f t u)).symm
      apply le_tau hr
      refine ⟨fun i=> f (e i),?_⟩
      have E (i:Fin (panel f t u).card) :readout t (f (e i))=u:=(mem_filter.mp (e i).2).2
      have inj:Function.Injective (fun i=> (e i).val):=Subtype.val_injective.comp e.injective
      intro i j k ij ik jk L
      exact cap _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk)
        ((Torus.split co _ _ _).mpr ⟨L,vertical_line hm
          ((E j).trans (E i).symm) ((E k).trans (E i).symm)⟩)
    have total:∑ u:ZMod m, (panel f t u).card=∑ _u:ZMod m, tau r s:=by
      unfold panel
      rw [sum_card_fiberwise_eq_card_filter univ univ (fun i=>readout t (f i))]
      simp [size,ZMod.card]
    exact (sum_eq_sum_iff_of_le le).mp total w (mem_univ w)
  intro t c
  rw [←count t c]
  congr 1
  ext i
  rw [pick,panel,mem_filter,mem_filter,←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_add,Int.cast_mul,readout,col,low,sub_eq_iff_eq_add',mem_univ]

theorem saturatedRule (hr:0<r) (hm:0<m) (co:(r*s).Coprime (m*n))
    (cap:Cap (r*m) (s*n) f) (size:Fintype.card ι=m*tau r s)
    {u:ℤ→ℤ} (U:Local m u):
    (pick m u f univ).card=tau r s:= (saturatedTest hr hm co cap size).every hm U

theorem saturatedPartition (hr:0<r) (hp:p.Prime) (co:(r*s).Coprime (p^a*n))
    (cap:Cap (r*p^a) (s*n) f) (size:Fintype.card ι=p^a*tau r s):
    Partition p a f (tau r s) univ:=
  (affine_iff.mp (saturatedTest hr (Nat.pow_pos hp.pos) co cap size)).partition hp

#print axioms saturatedRule
#print axioms saturatedPartition

end Torus.Projection
