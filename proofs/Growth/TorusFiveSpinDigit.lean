import TorusFiveSpinColors
import TorusFiveDigitTest
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.TwoRows
variable {c j:ℕ} {U V':ZMod p→Point}

omit [Fact p.Prime] in
theorem slope_step {A B C:Point} (hc:c.Prime) (x:col c A=col c B)
    (ne:¬Line c (c^k) A B C) (same:B.2≡A.2 [ZMOD (c^j:ℕ)]) :
    j<k ∧ C.2≡A.2 [ZMOD (c^j:ℕ)] := by
  let _:Fact c.Prime:=⟨hc⟩
  obtain ⟨i,lt,a,b,z⟩:=line_test.mp ne
  have v:j≤ i:=by
    by_contra! h
    have l:=same.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow c h))
    rw [pow_succ] at l
    have w : digit c (c^i) B=digit c (c^i) A := (cast_y (Nat.pow_pos hc.pos) a).mpr l
    apply z
    unfold det xy
    dsimp only
    change (col c B-col c A)* _-(digit c (c^i) B-digit c (c^i) A)*_=0
    rw [w,x,sub_self,sub_self,zero_mul,zero_mul,sub_zero]
  exact ⟨v.trans_lt lt,b.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow c v))⟩

structure Clear (c k:ℕ) (f g:F→F) (U V:F→Point) : Prop where
  fixed : ∀ t x,col c (U t)=col c (U x)
  free : ∀ t x v,t≠x→det (t,f t) (x,f x) (v,g v)=0→¬Line c (c^k) (U t) (U x) (V v)

def constantThrough (f g:F→F) (U V:F→Point) (b:ℕ) :=
  ∀ t∈regular f g,∀x∈regular f g,(U x).2≡(U t).2 [ZMOD b] ∧ (V x).2≡(U t).2 [ZMOD b]

def digitColor (c j:ℕ) [NeZero c] (U:F→Point) (x:F):Fin c:=
   (Fintype.equivFinOfCardEq (ZMod.card c)) (digit c (c^j) (U x))

theorem Clear.close (hc:c.Prime) [NeZero c] (r:Clear c k f g U V')
    (h:constantThrough f g U V' (c^j)) :
    ClosedColors f g (digitColor c j U) (digitColor c j V') := by
  intro t ht x hx n eq v hv det
  have l:digit c (c^j) (U x)=digit c (c^j) (U t):=
    (Fintype.equivFinOfCardEq (ZMod.card c)).injective eq.symm
  have a:=(cast_y (Nat.pow_pos hc.pos) (h t ht x hx).1).mp l
  rw [←pow_succ] at a
  have b:=(slope_step hc (r.fixed _ _) (r.free _ _ _ n det) a).2
  rw [pow_succ] at b
  exact congrArg (Fintype.equivFinOfCardEq (ZMod.card c))
    ((cast_y (Nat.pow_pos hc.pos) (h t ht v hv).2).mpr b)

#print axioms Clear.close
end
end Torus.Mirror.Spin
