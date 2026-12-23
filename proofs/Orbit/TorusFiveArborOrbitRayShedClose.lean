import TorusFiveArborOrbitRayShedRegular
namespace Torus.Duplex.Ridge.Peel
open Digits Ovals Finset Mirror.Spin Strips
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f g : ZMod p→ZMod p}
open Torus.Chord Torus.TwoRows
variable {c j:ℕ} {U V':ZMod p→Point}

theorem regular_prefixes (hc:c.Prime) (size:Duo.Sufficient c p)
    (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g)) (ne:f≠g)
    (r:LocalClear c k f g U V') (s:LocalClear c k g f V' U) (j:ℕ) :
    constantThrough f g U V' (c^j) := by
  let _:NeZero c:=⟨hc.ne_zero⟩
  induction j with
  | zero=>simp [constantThrough,Int.modEq_one]
  | succ j ih=>
    obtain ⟨i,u⟩:=size.colors hf hg ne (r.close hc ih) (s.close hc ih.symm)
    intro t ht x hx
    have d:TwoRows.digit c (c^j) (U x)=TwoRows.digit c (c^j) (U t):=
      (Fintype.equivFinOfCardEq (ZMod.card c)).injective
        ((u x hx).1.trans (u t ht).1.symm)
    have w:TwoRows.digit c (c^j) (V' x)=TwoRows.digit c (c^j) (U t):=
      (Fintype.equivFinOfCardEq (ZMod.card c)).injective
        ((u x hx).2.trans (u t ht).1.symm)
    rw [pow_succ]
    exact ⟨(cast_y (Nat.pow_pos hc.pos) (ih t ht x hx).1).mp d,
      (cast_y (Nat.pow_pos hc.pos) (ih t ht x hx).2).mp w⟩

theorem coincide_regular (hc:c.Prime) (size:Duo.Sufficient c p)
    (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g))
    (r:LocalClear c k f g U V') (s:LocalClear c k g f V' U) : f=g := by
  by_contra ne
  have hp:=size.size
  obtain ⟨D,a⟩:=Mirror.Spin.chart (by omega:2<p) hf hg
  have sz:=a.size ne
  obtain ⟨v,hv⟩:=card_pos.mp (by omega:0<(regular f g).card)
  have nz:=(a.regular v).mpr (mem_regular.mp hv)
  obtain ⟨t,ht,x,hx,n,d⟩:=through (by omega) (by omega:3*p<4*(regular f g).card) nz
  have w:=r.free t ht x hx v hv n (a.transfer t x v d)
  have u:=(regular_prefixes hc size hf hg ne r s k t ht x hx).1
  exact (lt_irrefl k) (slope_step hc (r.fixed _ _) w u).1


end
end Torus.Duplex.Ridge.Peel
