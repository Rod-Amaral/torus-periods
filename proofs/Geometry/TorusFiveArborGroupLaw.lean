import TorusFiveArborGroupExpand
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

def Grouped (r s p a k D b t:ℕ):Prop:=
  ∃f:Fin t→Fin (p^k)→Point, ∃c:Fin t→ℕ,
    Cap (r*p^(a+k)) (s*p^b) (Function.uncurry f) ∧ Invariant r s f ∧ Ready p a (a+k) D f c

theorem Grouped.base (hr:(r*s).Coprime p) (hk:0<k)
    (Q:Grouped r s p a k D b n):Base r s p a D n:=by
  obtain ⟨_,_,G,I,E⟩:=Q
  exact compressBase hr G I E (by omega)

theorem Base.grouped (hr:0<r) (hs:0<s) (co:r.Coprime p) (hk:0<k)
    (B:Base r s p a D n):
    Grouped r s p a k D (a+D+heightIndex p k) n:=by
  obtain ⟨g,G,S⟩:=B
  obtain ⟨z,W⟩:=attained p hk
  exact ⟨_,_,expand co hr hs (index_le p hk) G S W,inherited.invariant,extendedReady co W.lip S⟩

theorem grouped_iff (hr:0<r) (hs:0<s) (co:(r*s).Coprime p) (hk:0<k):
    Grouped r s p a k D (a+D+heightIndex p k) n ↔ Base r s p a D n:=
  ⟨Grouped.base co hk,Base.grouped hr hs (co.of_dvd_left (dvd_mul_right _ _)) hk⟩

theorem Grouped.count (hr:0<r) (hs:0<s) (co:(r*s).Coprime p)
    (G:Grouped r s p a k D b (p^a*tau r s)):
    tau (r*p^(a+k)) (s*p^b)=p^(a+k)*tau r s:=by
  obtain ⟨f,_,H,_⟩:=G
  refine le_antisymm (amplify_bound (prime p) hr hs co _ _) ?_
  have N:Fintype.card (Fin (p^a*tau r s)×Fin (p^k))=p^(a+k)*tau r s:=by
    simp [pow_add,mul_right_comm]
  let e:Fin (p^(a+k)*tau r s)≃(Fin (p^a*tau r s)×Fin (p^k)):=
    (Fintype.equivFinOfCardEq N).symm
  exact le_tau (Nat.mul_pos hr (Nat.pow_pos (prime p).pos)) ⟨fun i=>Function.uncurry f (e i),
    fun _ _ _ ij il jl=>H _ _ _ (e.injective.ne ij) (e.injective.ne il) (e.injective.ne jl)⟩

theorem Base.count (hr:0<r) (hs:0<s) (co:(r*s).Coprime p)
    (B:Base r s p a D (p^a*tau r s)):
    tau (r*p^a) (s*p^(a+D))=p^a*tau r s:=by
  obtain ⟨g,G,_⟩:=B
  exact le_antisymm (amplify_bound (prime p) hr hs co _ _)
    (le_tau (Nat.mul_pos hr (Nat.pow_pos (prime p).pos)) ⟨_,G⟩)

#print axioms grouped_iff
#print axioms Grouped.count
#print axioms Base.count

end Torus.Compression
