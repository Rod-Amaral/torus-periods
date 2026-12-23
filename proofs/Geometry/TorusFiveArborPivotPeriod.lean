import TorusFiveArborPivotNetwork
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

def Family (r s p a k D b t:ℕ):Prop:=
  ∃f:Fin t→Fin (p^k)→Point, ∃c:Fin t→ℕ, ∃σ:Fin t→Fin (p^k),
    Cap (r*p^(a+k)) (s*p^b) (Function.uncurry f) ∧ Invariant r s f ∧ Network p a (a+k) D f c σ

omit [Fact p.Prime] in
theorem ofGrouped (hk:0<k) (G:Grouped r s p a k D b t):Family r s p a k D b t:=by
  obtain ⟨f,c,H,I,E⟩:=G
  obtain ⟨σ,M⟩:=fromReady E (by omega)
  exact ⟨f,c,σ,H,I,M⟩

theorem Family.base (co:(r*s).Coprime p)
    (Q:Family r s p a k D b t):Base r s p a D t:=by
  obtain ⟨_,_,_,G,I,E⟩:=Q
  exact ⟨_,E.project co G I (by omega),E.sep⟩

theorem family_iff (hr:0<r) (hs:0<s) (co:(r*s).Coprime p) (hk:0<k):
    Family r s p a k D (a+D+heightIndex p k) t ↔ Base r s p a D t:=
  ⟨Family.base co,fun B=>ofGrouped hk ((grouped_iff hr hs co hk).mpr B)⟩

def Tables (r p a D:ℕ):Prop:=
  ∀s∈(period r).divisors,∃k,0<k ∧ ∃b,Family r s p a k D b (p^a*tau r s)

theorem tables_iff (hr:0<r) (co:r.Coprime p):
    Tables r p a D ↔ Bases r p a D:=by
  constructor
  · intro T s S
    obtain ⟨_,_,_,G⟩:=T _ S
    exact G.base (divisor_coprime (prime p) co S)
  intro Q s S
  obtain ⟨k,K,b,G⟩:=(bases_iff hr co).mp Q _ S
  exact ⟨k,K,b,ofGrouped K G⟩

theorem Tables.period (hr:0<r) (co:r.Coprime p) (ha:0<a) (T:Tables r p a D):
    2*r≤p^D ∧ (exactFormula (r*p^a)).factorization p≤a+D ∧
    ∀k,0<k → (exactFormula (r*p^(a+k))).factorization p≤a+D+heightIndex p k:=by
  have B:=(tables_iff hr co).mp T
  exact ⟨B.size hr,B.period hr co ha⟩

#print axioms family_iff
#print axioms tables_iff
#print axioms Tables.period

end Pivot

end Torus.Compression
