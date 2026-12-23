import TorusFiveArborPackUniversal
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

def Every (r p a b D:ℕ):Prop:=
  ∀s,0<s → s.Coprime p → Universal r s p a b D

theorem every_iff (hr:0<r) (co:r.Coprime p) (ha:0<a):
    Every r p a b D ↔ b≤D ∧ 2*r<threshold p a (p^(D-b)+1):=by
  constructor
  · intro E
    have H:=period_pos r
    have C:(r*period r).Coprime p:=divisor_coprime (prime p) co
      (Nat.mem_divisors.mpr ⟨dvd_refl _,H.ne'⟩)
    have V:=(universal_iff hr H C ha).mp (E _ H (C.of_dvd_left (dvd_mul_left _ _)))
    rw [tau_full_period stabilize r hr] at V
    exact V
  rintro ⟨B,U⟩ s hs cs
  exact (universal_iff hr hs (co.mul_left cs) ha).mpr ⟨B,(tau_bound r s).trans_lt U⟩

theorem simple_iff (hr:0<r) (co:r.Coprime p) (ha:0<a):
    Every r p a b b ↔ 2*r≤1+a*(p-1):=by
  rw [every_iff hr co ha,Nat.sub_self,pow_zero,second]
  omega

theorem closed (hr:0<r) (co:r.Coprime p) (ha:0<a):
    Every r p a b D ↔ b≤D ∧
      2*r<∑i∈range (a+1),a.choose i*(p-1)^i*(p^(D-b)+1-i):=by
  rw [every_iff hr co ha,binomial]

#print axioms closed
#print axioms simple_iff

end Packing

end Torus.Compression
