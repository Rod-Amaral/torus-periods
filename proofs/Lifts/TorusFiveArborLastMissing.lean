import TorusFiveArborLastRepeat
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

def Shift (p j x y:ℕ) (ξ:ZMod p):Prop:=
  ∃u:ℤ,(y:ℤ)-x=(p:ℤ)^j*u ∧ (u:ZMod p)=ξ

theorem Shift.exact (D:Shift p j x y ξ) (N:ξ≠0):Exact p j ((y:ℤ)-x):=by
  obtain ⟨u,Q,F⟩:=D
  rw [Exact,Q,pow_succ]
  refine ⟨dvd_mul_right _ _,?_⟩
  intro V
  have P:p≠0:=(prime p).ne_zero
  have H:= (mul_dvd_mul_iff_left (pow_ne_zero j (Int.natCast_ne_zero.mpr P))).mp V
  exact N (F.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr H))

omit [Fact p.Prime] in
theorem Shift.slots (J:j<m) (D:Shift p j x y ξ) (α β:ZMod p):
    Shift p j (slot p m x α) (slot p m y β) ξ:=by
  obtain ⟨v,V⟩:=pow_dvd_pow (p:ℤ) J
  obtain ⟨u,Q,F⟩:=D
  refine ⟨u+p*v*(β.val-(α.val:ℤ)),?_,?_⟩
  · simp only [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,V,pow_succ]
    linear_combination Q
  simp [F]

theorem Shift.meets (D:Shift p j x y ξ) (N:ξ≠0) (J:j<m) (K:(p:ℤ)^(j+d)∣z y-z x)
    (Q:tint p (j+d) z y=tint p (j+d) z x+r*ξ):meets m d z r x y:=by
  refine ⟨j,J,D.exact N,?_⟩
  obtain ⟨_,E,F⟩:=D
  exact tint_match K E (by rw [Q,F];ring)

def Missing (m j:ℕ) (f:ℕ→ZMod p→ZMod p) (x:ℕ) : Prop :=
  ∃α r:ZMod p,r≠0 ∧ ∀y<p^m,∀ξ:ZMod p,ξ≠0 → Shift p j x y ξ →
    ∀β:ZMod p, f y β≠f x α+r*ξ

def Blocked (m:ℕ) (f:ℕ→ZMod p→ZMod p) (x:ℕ):Prop :=
  ∃j<m, Missing m j f x

theorem missing (H:Feasible p (m+1) n z) (K:Together p m z (range (p^(m+1))))
    (X:x<p^m) (U:w<p^(m+1)) (F:Full p m d z r (slot p m x α) w)
    (R:r≠0) (D:0<d) (V:d≤m):Missing m (m-d) (paint p m z) x:=by
  refine ⟨α,r,R,?_⟩
  intro y Y ξ T W γ E
  have B:=W.slots (by omega:m-d<m) α γ
  have A:slot p m y γ≠w:=by
    intro I
    have Q:=(B.exact T).2
    rw [I] at Q
    exact Q ((pow_dvd_pow _ (by omega:m-d+1≤m)).trans F.1.1)
  apply F.alone H (slot_lt X _) U (slot_lt Y _) A (.inl R)
  apply B.meets T (by omega)
  · rw [Nat.sub_add_cancel V]
    exact K _ (mem_range.mpr (slot_lt X _)) _ (mem_range.mpr (slot_lt Y _))
  rw [Nat.sub_add_cancel V]
  exact E

end Last

end Torus.Chain.Canopy
