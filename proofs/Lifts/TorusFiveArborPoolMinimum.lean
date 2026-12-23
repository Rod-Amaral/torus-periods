import TorusFiveArborPoolBounds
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

def boundary (p k:ℕ):ℕ:=p^(k/2)+p^(k-k/2)

theorem minimum (p k:ℕ) [Fact p.Prime] (u v:ℕ) (H:u+v=k):
    boundary p k≤p^u+p^v:=by
  have P:=(Fact.out:p.Prime).pos
  have R (u v:ℕ) (L:u≤v) (B:u+v=k):boundary p k≤p^u+p^v:=by
    have X:=Nat.pow_le_pow_right P (show u≤k-k/2 by omega)
    have T:1≤p^(k/2-u):=pow_pos P _
    rw [boundary,show v=k-k/2+(k/2-u) by omega,pow_add]
    have K:p^(k/2)=p^u*p^(k/2-u):=by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [K]
    nlinarith
  rcases le_total u v with V|V
  · exact R _ _ V H
  rw [add_comm]
  exact R _ _ V (by omega)

theorem twice (K:2≤k):2*boundary p k≤p^k+4:=by
  have Q (u:ℕ) (F:0<u):2≤p^u:=(Fact.out:p.Prime).two_le.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out:p.Prime).pos (show 1≤u from F))
  have A:=Q (k/2) (by omega)
  have B:=Q (k-k/2) (by omega)
  have R:p^k=p^(k/2)*p^(k-k/2):=by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  rw [boundary,R]
  nlinarith

theorem compulsory (H:Clear p k L G E) (A:I⊆E) (B:J⊆E)
    (C:Single p L I X) (F:Apart p L J I)
    (K:2≤k) (U:I.card≤p^k) (D:2*p^k+2<I.card+J.card+boundary p k):
    Safe p k I L G:=by
  have W:=twice (p:=p) K
  have V:Cell p k 0 L G E J I:=
    ⟨H,F,B,A,by omega,fun _ X _ Y=>by rw [pow_one];exact (C _ X).trans (C _ Y).symm,
      by simp [Same,Int.modEq_iff_dvd],by simp [Same,Int.modEq_iff_dvd]⟩
  by_contra R
  have S:=(V.bounds (Nat.zero_add k) (minimum p k)).2 R
  omega

#print axioms compulsory

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
