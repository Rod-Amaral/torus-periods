import TorusFiveArborTiltFill
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

open Transversal Strips
variable [Fintype ι]

def AtMost (m k:ℕ) [NeZero m] (f:ι→Point):Prop:=
  ∀ t c:ZMod m,(panel f t c).card≤k

def extra (f:ι→Point) (w:Point):Option ι→Point:=fun i=>i.elim w f

noncomputable def virtual (m k:ℕ) [NeZero m] (f:ι→Point):Point:=
  (↑((k:ZMod m)*(∑c:ZMod m,c)).val-∑i,(f i).1,-∑i,(f i).2)

theorem tiltedSum [NeZero m] (k:ℕ) (f:ι→Point) (t:ZMod m):
    ∑i,readout t (extra f (virtual m k f) i)=(k:ZMod m)*∑c:ZMod m,c:=by
  rw [Fintype.sum_option]
  change readout t (virtual m k f)+(∑i,readout t (f i))=_
  simp only [readout,col,low,virtual,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,
    Int.cast_neg,Int.cast_sum,sum_sub_distrib,←mul_sum]
  ring

/-- All deficits in the straight projections are supplied by one
    virtual entry, determined modulo m by the two coordinate sums. -/
theorem fillOne [NeZero m] (size:Fintype.card ι+1=m*k) (B:AtMost m k f):
    AffineTest m k (extra f (virtual m k f)) univ:=by
  let G:=extra f (virtual m k f)
  have E (t c:ZMod m):(panel G t c).card=k:=
    fillCount (g:=fun i=>readout t (G i)) size (B t) (tiltedSum k f t) c
  intro t c
  apply Eq.trans _ (E t c)
  congr 1
  ext i
  simp only [pick,panel,mem_filter,←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_add,Int.cast_mul,readout,col,low,sub_eq_iff_eq_add',mem_univ,G]

theorem oneLocal [NeZero m] (size:Fintype.card ι+1=m*k) (B:AtMost m k f)
    {u:ℤ→ℤ} (U:Local m u):
    (pick m u f univ).card+
      (if (virtual m k f).1 ≡ u (virtual m k f).2 [ZMOD m] then 1 else 0)=k:=by
  have E:=(fillOne size B).every (NeZero.pos m) U
  rw [pick,card_filter,Fintype.sum_option,add_comm] at E
  rw [pick,card_filter]
  exact E

#print axioms fillOne
#print axioms oneLocal

end Torus.Projection
