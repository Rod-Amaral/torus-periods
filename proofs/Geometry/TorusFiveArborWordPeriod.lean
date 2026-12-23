import TorusFiveArborWordRefined
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Round

def Decomposes (r s p a k D b t:ℕ) [Fact p.Prime]:Prop:=
  ∃f:Fin t→Fin (p^k)→Point, ∃σ:Fin t→Fin (p^k),
    Cap (r*p^(a+k)) (s*p^b) (Function.uncurry f) ∧
      ((Invariant r s f ∧ Joint p a k D f (fun i=>f i (σ i))) ∨
       (Constant r s f ∧ Refined p a k D f (fun i=>f i (σ i))))

theorem Decomposes.base (co:(r*s).Coprime p)
    (Q:Decomposes r s p a k D b t):Base r s p a D t:=by
  obtain ⟨_,_,G,⟨I,E⟩|⟨I,E⟩⟩:=Q
  · exact ⟨_,E.project co G I,E.sep⟩
  exact ⟨_,E.project co G I,E.sep⟩

theorem ofSupported (Q:Supported r s p a k D b t):Decomposes r s p a k D b t:=by
  obtain ⟨f,σ,G,I,E⟩:=Q
  exact ⟨f,σ,G,.inl ⟨I,E⟩⟩

theorem include_old (Q:Fan.Decomposes r s p a k D b t):Decomposes r s p a k D b t:=by
  obtain ⟨f,σ,H,Q⟩:=Q
  exact ⟨f,σ,H,Q.imp id (fun ⟨I,T⟩=>⟨I,refine_test T⟩)⟩

theorem decomposes_iff (hr:0<r) (hs:0<s) (co:(r*s).Coprime p) (hk:0<k):
    Decomposes r s p a k D (a+D+heightIndex p k) t ↔ Base r s p a D t:=
  ⟨Decomposes.base co,fun B=>ofSupported ((supported_iff hr hs co hk).mpr B)⟩

def Possible (r p a D:ℕ) [Fact p.Prime]:Prop:=
  ∀s∈(Torus.period r).divisors,∃k,0<k ∧ ∃b,Decomposes r s p a k D b (p^a*tau r s)

theorem possible_iff (hr:0<r) (co:r.Coprime p):
    Possible r p a D ↔ Bases r p a D:=by
  constructor
  · intro V s S
    obtain ⟨_,_,_,Q⟩:=V _ S
    exact Q.base (divisor_coprime (prime p) co S)
  intro B s S
  obtain ⟨k,K,b,G⟩:=(bases_iff hr co).mp B _ S
  exact ⟨k,K,b,ofSupported (ofFamily (ofGrouped K G))⟩

theorem Possible.growth (hr:0<r) (co:r.Coprime p) (ha:0<a) (V:Possible r p a D):
    2*r≤p^D ∧ (exactFormula (r*p^a)).factorization p≤a+D ∧
    ∀k,0<k → (exactFormula (r*p^(a+k))).factorization p≤a+D+heightIndex p k:=by
  have B:=(possible_iff hr co).mp V
  exact ⟨B.size hr,B.period hr co ha⟩

#print axioms decomposes_iff
#print axioms possible_iff
#print axioms Possible.growth

end Round

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
