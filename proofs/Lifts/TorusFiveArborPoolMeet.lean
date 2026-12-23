import TorusFiveArborPoolFour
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

def Meet (p k:ℕ) (F G:ι→ℤ) (i j:ι) (t:ℤ):Prop:=
  G j-G i≡t*(F j-F i) [ZMOD (p:ℤ)^k]

omit [Fact p.Prime] in
theorem Meet.swap (H:Meet p k L G i j X):Meet p k L G j i X:=by
  unfold Meet
  rw [←neg_sub,←neg_sub (L j),mul_neg]
  exact Int.ModEq.neg H

omit [Fact p.Prime] in
theorem Meet.touch (H:Meet p k L G i j X):On p k L G j X (G i-X*L i):=by
  have P:=Int.ModEq.add_right (G i) H
  rw [sub_add_cancel] at P
  unfold On
  convert P using 1
  ring

omit [Fact p.Prime] in
theorem Meet.only (P:Clear p k L G E) (A:i∈E) (B:j∈E) (C:l∈E)
    (AB:i≠j) (AC:i≠l) (H:Meet p k L G i j X) (T:Meet p k L G i l X):j=l:=by
  by_contra Z
  exact P _ A _ B _ C AB AC Z _ _ (by simp [On]) H.touch T.touch

omit [Fact p.Prime] in
theorem Meet.change (H:Meet p k L G i j X) (S:X≡Y [ZMOD (p:ℤ)^k]):
    Meet p k L G i j Y:=Int.ModEq.trans H (S.mul_right _)

omit [Fact p.Prime] in
theorem Meet.more (H:Meet p k L G i j X) (D:h≤k) (U:(p:ℤ)^h∣L j-L i) (Y:ℤ):
    Meet p k L G i j (X+(p:ℤ)^(k-h)*Y):=by
  apply Int.ModEq.trans H
  rw [Int.modEq_iff_dvd,add_mul,add_sub_cancel_left,mul_assoc]
  have V:=mul_dvd_mul (dvd_refl ((p:ℤ)^(k-h))) (dvd_mul_of_dvd_right U Y)
  rwa [←pow_add,Nat.sub_add_cancel D] at V

theorem unit (D:¬(p:ℤ)∣L j-L i) (G:ι→ℤ) (k:ℕ):
    ∃X,Meet p k L G i j X:=ratio (h:=0) ⟨by simp,by simpa using D⟩ (by simp) _

#print axioms Meet.only
#print axioms Meet.more

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
