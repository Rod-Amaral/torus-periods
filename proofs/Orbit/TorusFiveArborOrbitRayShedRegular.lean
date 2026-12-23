import TorusFiveArborOrbitRayShedRaise
namespace Torus.Duplex.Ridge.Peel
open Digits Ovals Finset Mirror.Spin Strips
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f g : ZMod p→ZMod p}
open Torus.Chord Torus.TwoRows
variable {c j:ℕ} {U V':ZMod p→Point}

structure LocalClear (c k:ℕ) (f g:F→F) (U V:F→Point) : Prop where
  fixed : ∀ t x,TwoRows.col c (U t)=TwoRows.col c (U x)
  free : ∀ t∈regular f g,∀x∈regular f g,∀v∈regular f g,t≠x→det (t,f t) (x,f x) (v,g v)=0→¬Line c (c^k) (U t) (U x) (V v)

theorem LocalClear.close (hc:c.Prime) [NeZero c] (r:LocalClear c k f g U V')
    (h:constantThrough f g U V' (c^j)) :
    ClosedColors f g (digitColor c j U) (digitColor c j V') := by
  intro t ht x hx n eq v hv det
  have l:TwoRows.digit c (c^j) (U x)=TwoRows.digit c (c^j) (U t):=
    (Fintype.equivFinOfCardEq (ZMod.card c)).injective eq.symm
  have a:=(cast_y (Nat.pow_pos hc.pos) (h t ht x hx).1).mp l
  rw [←pow_succ] at a
  have b:=(slope_step hc (r.fixed _ _) (r.free _ ht _ hx _ hv n det) a).2
  rw [pow_succ] at b
  exact congrArg (Fintype.equivFinOfCardEq (ZMod.card c))
    ((cast_y (Nat.pow_pos hc.pos) (h t ht v hv).2).mpr b)


end
end Torus.Duplex.Ridge.Peel
