import TorusFiveArborPoolEdge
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

namespace Pool
variable {L:ι→ℤ} {T:Finset ι}

namespace Full
variable {F₁₁:ι→ℤ} {R₁:Finset ι}

namespace Threshold
variable {S:Finset ι} {c:ℕ}

namespace Example
variable {x y z:ℕ×ℕ}

theorem ht (A:x∈grid p k h r):x.2<p^k:=by
  simp only [mem_grid,left,mem_insert,rest,mem_filter,mem_range] at A
  have:=pow_pos (Fact.out:p.Prime).pos k
  omega

theorem different (A:x∈grid p k h r) (C:y∈grid p k h r)
    (Q:On p k addr valAt x t₀ c₀) (R:On p k addr valAt y t₀ c₀) (D:x≠y):
    x.1≠y.1:=by
  intro T
  have K:(x.2:ℤ)≡y.2 [ZMOD (p:ℤ)^k]:=by
    simp only [On,addr,valAt,T] at Q R
    exact Q.trans R.symm
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at K
  exact D (Prod.ext T (K.eq_of_lt_of_lt (ht A) (ht C)))

theorem clear (H:0<h) (B:h+r=k):Clear p k addr valAt (grid p k h r):=by
  intro x A y C z D xy xz yz t c Q R V
  have K:=different A C Q R xy
  have M:=different A D Q V xz
  have N:=different C D R V yz
  have W (u:ℕ) (T:u=0 ∨ u=1 ∨ u=p^h):
      ∃i∈grid p k h r,On p k addr valAt i t c ∧ i.1=u:=by
    have X:=mem_grid.mp A
    have Y:=mem_grid.mp C
    have Z:=mem_grid.mp D
    have P:x.1=u ∨ y.1=u ∨ z.1=u:=by omega
    rcases P with P|P|P
    · exact ⟨x,A,Q,P⟩
    · exact ⟨y,C,R,P⟩
    exact ⟨z,D,V,P⟩
  obtain ⟨i,X,U₁,L⟩:=W 0 (by simp)
  obtain ⟨j,Y,U₂,O⟩:=W 1 (by simp)
  obtain ⟨l,Z,U₃,F⟩:=W (p^h) (by simp)
  rw [mem_grid] at Z
  have:=big (p:=p) H
  have G:l.2=0:=by omega
  apply no_line H B X Y U₁ U₂ _ L O
  simpa only [On,addr,valAt,G,F,Nat.cast_zero,Int.natCast_pow] using U₃

#print axioms clear

end Example

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
