import TorusFiveArborChoice729
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

namespace Examples
variable {δ:ℤ}

def sq (p x:ℕ):ℤ:=(x:ℤ)^2 % p

def Miss (p:ℕ) (δ:ℤ):Prop:=∀x:ℕ,¬(p:ℤ) ∣ sq p x-δ

theorem existsMiss (odd:2<p):∃δ,Miss p δ:=by
  let f:ZMod p→ZMod p:=fun t=>t^2
  have K:¬Function.Surjective f:=by
    intro S
    have I:=Finite.injective_iff_surjective.mpr S
    have A:(1:ZMod p)= -1:=I (by simp [f])
    have B:((2:ℕ):ZMod p)=0:=by
      rw [Nat.cast_ofNat,show (2:ZMod p)=1+1 by norm_num]
      exact eq_neg_iff_add_eq_zero.mp A
    exact (Nat.not_dvd_of_pos_of_lt (by decide:0<2) odd) ((ZMod.natCast_eq_zero_iff _ _).mp B)
  unfold Function.Surjective at K
  push Not at K
  obtain ⟨v,V⟩:=K
  refine ⟨v.val,?_⟩
  intro x A
  have E:((v.val:ℤ):ZMod p)=(sq p x:ZMod p):=by
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
    exact A
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at E
  apply V (x:ZMod p)
  rw [E,sq]
  simp [f]

omit [Fact p.Prime] in
theorem sq_mod (p x:ℕ):sq p x≡(x:ℤ)^2 [ZMOD p]:=by
  simp [sq,Int.ModEq]

omit [Fact p.Prime] in
theorem sq_congr (W:x%p=y%p):sq p x=sq p y:=by
  have G:(x:ℤ)≡y [ZMOD p]:=Int.natCast_modEq_iff.mpr W
  exact G.pow 2

omit [Fact p.Prime] in
theorem sq_iff : (p:ℤ)∣sq p y-sq p x ↔ sq p x=sq p y:=by
  rw [←Int.modEq_iff_dvd]
  simp [Int.ModEq,sq]

theorem twins (Q:x%p≠y%p) (B:sq p x=sq p y):x%p+y%p=p:=by
  let u:=x%p
  let v:=y%p
  have K:sq p u=sq p v:=by
    have L (w:ℕ):sq p (w%p)=sq p w:=sq_congr (Nat.mod_mod _ _)
    exact (L x).trans (B.trans (L y).symm)
  have A:((u:ℤ)^2)≡(v:ℤ)^2 [ZMOD p]:=K
  have M:(p:ℤ)∣((v:ℤ)-u)*(v+u:ℤ):=by
    convert Int.modEq_iff_dvd.mp A using 1
    ring
  have S:(p:ℤ)∣(v:ℤ)+u:=(Nat.prime_iff_prime_int.mp (prime p)).dvd_mul.mp M |>.resolve_left
    (by rw [←Int.modEq_iff_dvd,Int.natCast_modEq_iff];simpa [Nat.ModEq,u,v] using Q)
  rw [←Int.natCast_add,Int.natCast_dvd_natCast] at S
  have X:u<p:=Nat.mod_lt x (prime p).pos
  have Y:v<p:=Nat.mod_lt y (prime p).pos
  have G:u≠v:=Q
  change u+v=p
  obtain ⟨c,C⟩:=S
  have I:c<2:=by
    by_contra! h
    have:=Nat.mul_le_mul_left p h
    omega
  have V:c=0 ∨ c=1:=by omega
  rcases V with rfl|rfl <;> simp at C <;> omega

#print axioms existsMiss
#print axioms twins

end Examples

end Divide

end Chain

end Torus
