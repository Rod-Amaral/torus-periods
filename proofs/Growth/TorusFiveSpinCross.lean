import TorusFiveSpinTwice
import TorusFiveSplitCount
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Strips Torus.Stack
variable {a b c d q n:ℕ} {I:Type} [Fintype I] {G:I→Point}
variable {i j:I} {A B:ZMod p→I}

def Spread (r:ℕ) (G:I→Point) (i:I) :=
  ∀ j:ℤ,∃l:I,(G l).1≡(G i).1+r*j [ZMOD (c*p:ℕ)] ∧ (G l).2≡(G i).2 [ZMOD (c*p:ℕ)]

theorem spread (hc:c.Prime) (h:Uniform (c*p) n G) (i:I) :
    Spread (c:=c) (p:=p) p G i ∨ Spread (c:=c) (p:=p) c G i := by
  let e:=(Fintype.equivFinOfCardEq h.1).symm
  have cap:Cap (c*p) n (G ∘ e) := fun _ _ _ a b d =>
    h.2 _ _ _ (e.injective.ne a) (e.injective.ne b) (e.injective.ne d)
  have f:=@Shear.full_line c p n 1 1 hc (Tree.prime p)
  rw [pow_one,pow_one] at f
  obtain ⟨t,rfl⟩:=e.surjective i
  have z:=f _ cap t
  dsimp only [Shear.stride,Function.comp_apply] at z
  rw [Nat.mul_div_cancel_left _ hc.pos,Nat.mul_div_cancel _ (Tree.prime p).pos] at z
  rcases z with z|z
  · left;intro j
    obtain ⟨k,x,y⟩:=z j
    exact ⟨e k,(Int.modEq_iff_dvd.mpr x).symm,(Int.modEq_iff_dvd.mpr y).symm⟩
  right;intro j
  obtain ⟨k,x,y⟩:=z j
  exact ⟨e k,(Int.modEq_iff_dvd.mpr x).symm,(Int.modEq_iff_dvd.mpr y).symm⟩

theorem reach (h:¬p∣c) (x y:ZMod p) : ∃j:ℤ,x+(c:ZMod p)*j=y := by
  have ne:(c:ZMod p)≠0:=mt (ZMod.natCast_eq_zero_iff c p).mp h
  refine ⟨((y-x)/c).val,?_⟩
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,mul_div_cancel₀ _ ne];ring

#print axioms spread

end
end Torus.Mirror.Spin
