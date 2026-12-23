import TorusFiveArborPoolExample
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

theorem at_edge (H:0<h) (B:h+r=k) (A:x∈grid p k h r)
    (Q:On p k addr valAt x t₀ c₀)
    (T:(0:ℤ)≡t₀*(p:ℤ)^h+c₀ [ZMOD (p:ℤ)^k]) (X:x.1=0):
    c₀≡0 [ZMOD (p:ℤ)^k] ∧ (p:ℤ)^r∣t₀:=by
  have P:(x.2:ℤ)≡c₀ [ZMOD (p:ℤ)^k]:=by simpa [On,addr,valAt,X] using Q
  have K:(p:ℤ)^h∣c₀:=by
    have V:=(T.of_dvd (pow_dvd_pow _ (show h≤k by omega))).dvd_iff.mp
      (dvd_zero ((p:ℤ)^h))
    exact (dvd_add_right (dvd_mul_left _ _)).mp V
  have V:=(P.of_dvd (pow_dvd_pow _ (show h≤k by omega))).dvd_iff.mpr K
  rw [←Int.natCast_pow,Int.natCast_dvd_natCast] at V
  rw [mem_grid] at A
  have:=big (p:=p) H
  have E:x.2=0:=by
    have Z:x.2∈left p k h:=((A.resolve_left (by omega)).resolve_right (by omega)).2
    rw [left,mem_insert,rest,mem_filter] at Z
    exact Z.resolve_right (fun L=>L.2 V)
  rw [E,Nat.cast_zero] at P
  have J:=Int.modEq_zero_iff_dvd.mp (show t₀*(p:ℤ)^h≡0 [ZMOD (p:ℤ)^k] by
    simpa only [add_zero] using ((Int.ModEq.refl (n:=(p:ℤ)^k) (t₀*(p:ℤ)^h)).add P).trans T.symm)
  rw [←B,add_comm,pow_add,Int.mul_dvd_mul_iff_right
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out:p.Prime).ne_zero))] at J
  exact ⟨P.symm,J⟩

theorem no_line (H:0<h) (B:h+r=k) (A:x∈grid p k h r) (C:y∈grid p k h r)
    (Q:On p k addr valAt x t₀ c₀) (R:On p k addr valAt y t₀ c₀)
    (T:(0:ℤ)≡t₀*(p:ℤ)^h+c₀ [ZMOD (p:ℤ)^k]) (X:x.1=0) (Y:y.1=1):False:=by
  obtain ⟨M,N⟩:=at_edge H B A Q T X
  have K:(p:ℤ)^r∣c₀:=((M.of_dvd (pow_dvd_pow _ (show r≤k by omega))).dvd_iff.mpr (dvd_zero _))
  have U:(y.2:ℤ)≡t₀+c₀ [ZMOD (p:ℤ)^k]:=by simpa [On,addr,valAt,Y] using R
  have L:=(U.of_dvd (pow_dvd_pow _ (show r≤k by omega))).dvd_iff.mpr (dvd_add N K)
  rw [←Int.natCast_pow,Int.natCast_dvd_natCast] at L
  rw [mem_grid] at C
  have:=big (p:=p) H
  have Z:y.2∈rest p k r:=((C.resolve_left (by omega)).resolve_left (by omega)).2
  exact (mem_filter.mp Z).2 L

#print axioms no_line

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
