import TorusFivePivotBudget
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

def width (d:ℕ) := 200000*d^3
def rate (d:ℕ) := 40*(width d)^2
def former_threshold (d:ℕ) := 41*(rate d)^2

theorem width_simple (hd:0<d) : 100*d^2≤width d := by
  unfold width
  nlinarith [show d^2≤d^3 from Nat.pow_le_pow_right hd (by decide)]

theorem rate_simple (hd:0<d) : width d≤rate d := by
  have:=width_simple hd
  unfold rate
  nlinarith

theorem former_threshold_simple (hd:0<d) : 100*d^2≤former_threshold d := by
  apply (width_simple hd).trans
  apply (rate_simple hd).trans
  unfold former_threshold
  nlinarith

omit [Fact p.Prime] in
theorem select (hd:0<d) (big:former_threshold d≤p) :
    ∃e:ℕ,0<e ∧ 5*p^2+2*(rate d)*p≤rate d*e^2 ∧
      4*d*((32*d^2)*(4*(12*(2*(4*(e+2))+2))))<p := by
  unfold former_threshold at big
  have s:=rate_simple hd
  have t:=width_simple hd
  have u:width d≤p:=by nlinarith
  have pos:0<width d:=by nlinarith
  let e:=p/(width d)
  have pe:1≤e:=(Nat.le_div_iff_mul_le pos).mpr (by simpa using u)
  have bound:p≤2*width d*e:=(Nat.lt_mul_div_succ p pos).le.trans
    ((Nat.mul_le_mul_left _ (show e+1≤2*e by omega)).trans (by ring_nf;exact le_rfl))
  refine ⟨e,pe,?_,?_⟩
  · have l:2*(rate d)≤p:=by nlinarith
    have q:=Nat.pow_le_pow_left bound 2
    have r:=Nat.mul_le_mul_right p l
    unfold rate at r ⊢
    nlinarith only [q,r,sq_nonneg p]
  apply lt_of_lt_of_le _ (Nat.mul_div_le p (width d))
  change _<width d*e
  unfold width
  nlinarith only [Nat.mul_le_mul_left (d^3) (show 1≤e from pe),show 0<d^3 by positivity]


def threshold (d:ℕ) := Pivot.bound d

theorem threshold_simple (_hd:0<d) : 100*d^2≤threshold d := Pivot.basic d

#print axioms select
#print axioms threshold_simple
end
end Torus.Mirror.Spin
