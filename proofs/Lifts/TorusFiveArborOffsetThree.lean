import TorusFiveArborOffsetDigit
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

structure Three (p N h:ℕ) [Fact p.Prime] (F G:ι→ℤ) (E I J K:Finset ι) (δ:ZMod p):Prop where
  clear:Clear p N F G E
  pos:0<h
  diff:δ≠0
  fst:I⊆E
  snd:J⊆E
  thd:K⊆E
  low:Low p F I
  mid:High p h F J
  top:High p h F K
  zero:∀j∈J,remDigit p h (F j) 0=0
  last:∀l∈K,remDigit p h (F l) 0=δ

theorem Three.subset (P:Three p N h F₀ G E I J K δ)
    {I₁ J₁ K₁:Finset ι} (A:I₁⊆I) (B:J₁⊆J) (C:K₁⊆K):
    Three p N h F₀ G E I₁ J₁ K₁ δ:=
  ⟨P.clear,P.pos,P.diff,A.trans P.fst,B.trans P.snd,C.trans P.thd,
    fun _ x=>P.low _ (A x),fun _ y=>P.mid _ (B y),fun _ z=>P.top _ (C z),
    fun _ y=>P.zero _ (B y),fun _ z=>P.last _ (C z)⟩

theorem Three.finish (P:Three p N h F₀ G E I J K δ) (D:N=a+h)
    (X:Track p a F₀ G I t₀ c₀)
    (Y:Track p (a+h) F₀ G J t₀ c₀) (Z:Track p (a+h) F₀ G K t₀ c₀)
    (U:I.Nonempty) (V:J.Nonempty) (W:K.Nonempty):False:=by
  obtain ⟨i,B⟩:=U
  obtain ⟨j,C⟩:=V
  obtain ⟨l,A⟩:=W
  obtain ⟨_,Q,T⟩:=shift (X _ B) (P.low _ B) h
  have K₁:j≠l:=by
    rintro rfl
    exact P.diff ((P.last _ A).symm.trans (P.zero _ C))
  subst N
  exact P.clear _ (P.fst B) _ (P.snd C) _ (P.thd A)
    ((P.low.apart P.mid P.pos).disjoint B C) ((P.low.apart P.top P.pos).disjoint B A)
    K₁ _ _ T (Y.change P.mid Q _ C) (Z.change P.top Q _ A)

def sliceAt (I:Finset ι) (L:ι→ZMod p) (x:ZMod p):Finset ι:=I.filter (fun i=>L i=x)

omit [Fact p.Prime] in
theorem piece_of:sliceAt I F₁ α⊆I:=filter_subset _ _

omit [Fact p.Prime] in
theorem keep (V:I.Nonempty) (L:ι→ZMod p):∃x,(sliceAt I L x).Nonempty:=by
  obtain ⟨i,T⟩:=V
  exact ⟨_,i,mem_filter.mpr ⟨T,rfl⟩⟩

theorem mass (I:Finset ι) (L:ι→ZMod p): (∑x,(sliceAt I L x).card)=I.card:=
  (card_eq_sum_card_fiberwise (f:=L) (fun _ _=>mem_univ _)).symm

#print axioms Three.finish

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
