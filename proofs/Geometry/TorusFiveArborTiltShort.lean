import TorusFiveArborTiltVirtual
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

open Transversal Strips
variable [Fintype ι] {s:ℕ}

/-- An upper bound for projections, with no equality assumption. -/
theorem projectionBound [NeZero m] (hr:0<r) (co:(r*s).Coprime (m*n))
    (cap:Cap (r*m) (s*n) f):AtMost m (tau r s) f:=by
  intro t w
  have hm:=NeZero.pos m
  let e := (equivFin (panel f t w)).symm
  apply le_tau hr
  refine ⟨fun i=> f (e i),?_⟩
  have E (i:Fin (panel f t w).card) :readout t (f (e i))=w:=(mem_filter.mp (e i).2).2
  have inj:Function.Injective (fun i=> (e i).val):=Subtype.val_injective.comp e.injective
  intro i j k ij ik jk L
  exact cap _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk)
    ((Torus.split co _ _ _).mpr ⟨L,vertical_line hm
      ((E j).trans (E i).symm) ((E k).trans (E i).symm)⟩)

theorem capBound [NeZero m] (cap:Cap m n f):AtMost m 2 f:=by
  have H:Cap (1*m) (1*n) f:=by simpa using cap
  intro t c
  exact (projectionBound (by decide:0<1) (by simp) H t c).trans (tau_bound 1 1)

theorem oneShort [NeZero m] (hr:0<r) (co:(r*s).Coprime (m*n))
    (cap:Cap (r*m) (s*n) f) (size:Fintype.card ι+1=m*tau r s):
    ∃w:Point,∀u:ℤ→ℤ,Local m u →
      (pick m u f univ).card+(if w.1 ≡ u w.2 [ZMOD m] then 1 else 0)=tau r s:=
  ⟨_,fun _ U=>oneLocal size (projectionBound hr co cap) U⟩

#print axioms capBound
#print axioms oneShort

end Torus.Projection
