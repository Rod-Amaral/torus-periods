import TorusFiveArborTiltFar
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

theorem farSize (hp:p.Prime) (ha:0<a) (H:Bound (p^a) f V) (hi:i∈V):
    (far p f V i).card≤p^a:=le_trans (Nat.le_add_right _ _) (farBound hp ha H hi)

theorem twoDigits (hp:p.Prime) (ha:0<a) (H:Bound (p^a) f V)
    (large:3*p^a<2*V.card) (hi:i∈V) (hj:j∈V) (ne:digit p f i≠digit p f j):
    ∀l∈V,digit p f l=digit p f i ∨ digit p f l=digit p f j:=by
  intro l hl
  by_contra! h
  have B:2*V.card≤(far p f V i).card+(far p f V j).card+(far p f V l).card:=by
    unfold far
    rw [card_filter,card_filter,card_filter,←sum_add_distrib,←sum_add_distrib,mul_comm]
    rw [←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro x _
    split <;> split <;> split <;> first | decide | grind
  have X:=farSize hp ha H hi
  have Y:=farSize hp ha H hj
  have Z:=farSize hp ha H hl
  omega

theorem nearApart (hp:p.Prime) (ha:0<a) (H:Bound (p^a) f V)
    (large:2*p^a<V.card+p) (hi:i∈V) (hj:j∈V) (ne:i≠j)
    (same:digit p f i=digit p f j) (other:∃l∈V,digit p f i≠digit p f l):
    Apart p a (f i) (f j):=by
  obtain ⟨l,hl,L⟩:=other
  have X:=farSize hp ha H hl
  have Y:V.card≤(far p f V i).card+(far p f V l).card:=by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro j h
    by_cases v:digit p f j=digit p f i
    · exact mem_union_right _ (mem_filter.mpr ⟨h,by rw [v];exact L⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h,v⟩)
  by_contra no
  have Z:=farBound hp ha H hi
  have E:j∈(V.erase i) \ far p f V i:=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,hj⟩,fun h=>(mem_filter.mp h).2 same.symm⟩
  have W:=(nearHit hp ha same.symm no).trans
    (single_le_sum (f:=fun k=>hits (p^a) ((f k).1-(f i).1) ((f k).2-(f i).2))
      (fun _ _=>Nat.zero_le _) E)
  omega

theorem mixedSplit (hp:p.Prime) (ha:0<a) (H:Bound (p^a) f V)
    (large:2*p^a<V.card+p) (big:3*p^a<2*V.card)
    (hi:i∈V) (hj:j∈V) (ne:digit p f i≠digit p f j):Split p a f V:=by
  have L:=twoDigits hp ha H big hi hj ne
  refine ⟨fun x=>decide (digit p f x=digit p f i),?_⟩
  intro x hx y hy xy e
  have D:digit p f x=digit p f y:=by
    have X:=L x hx
    have Y:=L y hy
    simp only [decide_eq_decide] at e
    grind
  apply nearApart hp ha H large hx hy xy D
  by_cases v:digit p f x=digit p f i
  · exact ⟨_,hj,by rw [v];exact ne⟩
  exact ⟨_,hi,v⟩

#print axioms mixedSplit

end Near

end Torus.Projection
