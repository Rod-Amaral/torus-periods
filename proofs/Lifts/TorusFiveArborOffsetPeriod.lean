import TorusFiveArborOffsetCounts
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

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

def Decomposes (r s p a k D b t:ℕ) [Fact p.Prime]:Prop:=
  Fan.Round.Decomposes r s p a k D b t ∨
    ∃f:Fin t→Fin (p^k)→Point, ∃σ:Fin t→Fin (p^k),
      Cap (r*p^(a+k)) (s*p^b) (Function.uncurry f) ∧ Constant r s f ∧
        Counts r s p a k D f (fun i=>f i (σ i))

theorem Decomposes.base (co:(r*s).Coprime p)
    (Q:Decomposes r s p a k D b t):Base r s p a D t:=by
  rcases Q with Q|⟨_,_,G,I,H⟩
  · exact Q.base co
  exact ⟨_,H.project co G I,H.sep⟩

theorem decomposes_iff (hr:0<r) (hs:0<s) (co:(r*s).Coprime p) (hk:0<k):
    Decomposes r s p a k D (a+D+heightIndex p k) t ↔ Base r s p a D t:=
  ⟨Decomposes.base co,fun B=>.inl ((Fan.Round.decomposes_iff hr hs co hk).mpr B)⟩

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
  exact ⟨k,K,b,.inl (Fan.Round.ofSupported (ofFamily (ofGrouped K G)))⟩

theorem Possible.growth (hr:0<r) (co:r.Coprime p) (ha:0<a) (V:Possible r p a D):
    2*r≤p^D ∧ (exactFormula (r*p^a)).factorization p≤a+D ∧
    ∀k,0<k → (exactFormula (r*p^(a+k))).factorization p≤a+D+heightIndex p k:=by
  have B:=(possible_iff hr co).mp V
  exact ⟨B.size hr,B.period hr co ha⟩

#print axioms decomposes_iff
#print axioms possible_iff
#print axioms Possible.growth

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
