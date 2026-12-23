import TorusFiveArborGroupLaw
import TorusSaturation
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

def Bases (r p a D:ℕ):Prop:=
  ∀s∈(period r).divisors,Base r s p a D (p^a*tau r s)

/-- One family of compressed caps serves every length of tail. -/
theorem Bases.period (hr:0<r) (co:r.Coprime p) (ha:0<a)
    (B:Bases r p a D):
    (exactFormula (r*p^a)).factorization p≤a+D ∧
    ∀k,0<k → (exactFormula (r*p^(a+k))).factorization p≤a+D+heightIndex p k:=by
  have K {t u:ℕ} (ht:0<t) (Q:Amplifies r p t u):
      (exactFormula (r*p^t)).factorization p≤u:=by
    have M:1<r*p^t:=(Nat.one_lt_pow ht.ne' (prime p).one_lt).trans_le (Nat.le_mul_of_pos_left _ hr)
    obtain ⟨L,J⟩:=formula_period _ M
    exact (amplification_iff (prime p) hr ht co M L.1 J).mp Q
  constructor
  · apply K ha
    intro s S
    exact (B _ S).count hr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp S).1 (period_pos r))
      (divisor_coprime (prime p) co S)
  intro k hk
  apply K (by omega)
  intro s S
  have hs:=Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp S).1 (period_pos r)
  exact ((B _ S).grouped hr hs co hk).count hr hs (divisor_coprime (prime p) co S)

theorem Bases.size (hr:0<r) (B:Bases r p a D):2*r≤p^D:=by
  have U:=B (Torus.period r) (Nat.mem_divisors.mpr ⟨dvd_refl _,(period_pos r).ne'⟩)
  have K:=U.size
  rw [tau_full_period stabilize r hr,pow_add] at K
  exact Nat.le_of_mul_le_mul_left K (Nat.pow_pos (prime p).pos)

theorem bases_iff (hr:0<r) (co:r.Coprime p):
    Bases r p a D ↔ ∀s∈(period r).divisors, ∃k,0<k ∧
      ∃b,Grouped r s p a k D b (p^a*tau r s):=by
  constructor
  · intro B s S
    have hs:=Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp S).1 (period_pos r)
    exact ⟨1,by decide,_,(B _ S).grouped hr hs co (by decide:0<1)⟩
  intro T s S
  obtain ⟨k,K,b,G⟩:=T _ S
  exact G.base (divisor_coprime (prime p) co S) K

theorem all_tails (hr:0<r) (co:r.Coprime p) (ha:0<a)
    (T:∀s∈(period r).divisors, ∃k,0<k ∧
      ∃b,Grouped r s p a k D b (p^a*tau r s)):
    2*r≤p^D ∧ (exactFormula (r*p^a)).factorization p≤a+D ∧
    ∀k,0<k → (exactFormula (r*p^(a+k))).factorization p≤a+D+heightIndex p k:=by
  have B:=(bases_iff hr co).mpr T
  exact ⟨B.size hr,B.period hr co ha⟩

#print axioms Bases.period
#print axioms Bases.size
#print axioms bases_iff
#print axioms all_tails

end Torus.Compression
