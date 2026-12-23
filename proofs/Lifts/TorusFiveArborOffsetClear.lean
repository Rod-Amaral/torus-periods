import TorusFiveArborOffsetForge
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

namespace Forge
open Build
variable {x y z:ℤ×ℕ} {a₁ a₂ a₃:ℕ} {v₁ v₂:ℤ}

theorem clear (D:d<k) (W₂:(1-(p:ℤ)^h)*W≡1 [ZMOD (p:ℤ)^k])
    (H:(a₁-1)/p^(h+d)+(a₂-1)/p^d+(a₃-1)/p^d+2≤p^(k-d))
    (A:a₁≤p^k) (B:a₂≤p^k) (C:a₃≤p^k):
    Clear p k (col p h) (out p k d h W) (pile a₁ a₂ a₃):=by
  intro x X y Y z Z xy xz yz t c V U R
  rw [mem_pile] at X Y Z
  have E:x.1≠y.1:=separate D W₂ (by omega) (by omega) V U xy
  have F:x.1≠z.1:=separate D W₂ (by omega) (by omega) V R xz
  have G:y.1≠z.1:=separate D W₂ (by omega) (by omega) U R yz
  have P (u:ℤ) (n:ℕ) (Q:(u= -1 ∧ n=a₁) ∨ (u=0 ∧ n=a₂) ∨ (u=1 ∧ n=a₃)):
      ∃i<n,(digit p k d h u i:ℤ)≡target p h u t c [ZMOD (p:ℤ)^k]:=by
    have L:x.1=u ∨ y.1=u ∨ z.1=u:=by omega
    rcases L with rfl|rfl|rfl
    · exact ⟨x.2,by omega,hit W₂ V⟩
    · exact ⟨y.2,by omega,hit W₂ U⟩
    exact ⟨z.2,by omega,hit W₂ R⟩
  obtain ⟨i,I,M⟩:=P (-1) a₁ (by simp)
  obtain ⟨j,J,N⟩:=P 0 a₂ (by simp)
  obtain ⟨l,L,T⟩:=P 1 a₃ (by simp)
  norm_num [digit,target] at M N T
  apply Sums.avoid D H I J L B C
  apply T.trans
  symm
  convert N.add (M.mul_right ((p:ℤ)^h)) using 1
  ring

#print axioms clear

end Forge

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
