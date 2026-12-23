import TorusFiveArborMajorityJoint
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

theorem bothMethods (E:Network p a (a+k) D f c σ):
    Joint p a k D f (fun i=>f i (σ i)):=by
  let g:=fun i=>f i (σ i)
  have K {i j:ι} (N:¬Link p a k D f g i j):Bad p a g c i j:=
    ⟨fun Q=>N ⟨_,E.bound i,Q,.inl (E.group i)⟩,
      fun Q=>N ⟨_,E.bound j,Q,.inr (.inl (E.group j))⟩⟩
  refine ⟨E.sep,fun _ _ _ ij Q=>E.edges _ _ _ ij (K Q),?_⟩
  intro i j l ij il jl
  by_contra! L
  exact E.triangles _ _ _ ij il jl (K L.1) (K L.2.1) (K L.2.2)

theorem Broad.joint (E:Broad p a k D f g) (S:Separated p a D g):Joint p a k D f g:=by
  have K {i j:ι} (ij:i≠j):Link p a k D f g i j:=⟨D,le_rfl,S _ _ ij,.inr (.inr (E _ _ ij))⟩
  exact ⟨S,fun _ _ _ ij N=>False.elim (N (K ij)),fun _ _ _ ij _ _=>.inl (K ij)⟩

def Supported (r s p a k D b t:ℕ) [Fact p.Prime]:Prop:=
  ∃f:Fin t→Fin (p^k)→Point, ∃σ:Fin t→Fin (p^k),
    Cap (r*p^(a+k)) (s*p^b) (Function.uncurry f) ∧ Invariant r s f ∧
      Joint p a k D f (fun i=>f i (σ i))

theorem ofFamily (F:Family r s p a k D b t):Supported r s p a k D b t:=by
  obtain ⟨f,_,σ,H,I,E⟩:=F
  exact ⟨f,σ,H,I,bothMethods E⟩

theorem Supported.base (co:(r*s).Coprime p)
    (Q:Supported r s p a k D b t):Base r s p a D t:=by
  obtain ⟨_,_,G,I,E⟩:=Q
  exact ⟨_,E.project co G I,E.sep⟩

theorem supported_iff (hr:0<r) (hs:0<s) (co:(r*s).Coprime p) (hk:0<k):
    Supported r s p a k D (a+D+heightIndex p k) t ↔ Base r s p a D t:=
  ⟨Supported.base co,fun B=>ofFamily ((family_iff hr hs co hk).mpr B)⟩

theorem period (hr:0<r) (co:r.Coprime p) (ha:0<a)
    (V:∀s∈(Torus.period r).divisors,∃k b,Supported r s p a k D b (p^a*tau r s)):
    2*r≤p^D ∧ (exactFormula (r*p^a)).factorization p≤a+D ∧
    ∀k,0<k → (exactFormula (r*p^(a+k))).factorization p≤a+D+heightIndex p k:=by
  have B:Bases r p a D:=by
    intro s S
    obtain ⟨_,_,Q⟩:=V _ S
    exact Q.base (divisor_coprime (prime p) co S)
  exact ⟨B.size hr,B.period hr co ha⟩

#print axioms bothMethods
#print axioms supported_iff
#print axioms period

end Majority

end Pivot

end Torus.Compression
