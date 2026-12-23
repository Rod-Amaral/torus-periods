import TorusFiveArborPoolCharge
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

def drop (p:ℕ) (X:ℤ) (L:ι→ℤ) (i:ι):ℤ:=(L i-X)/p

def Single (p:ℕ) (L:ι→ℤ) (I:Finset ι) (X:ℤ):Prop:=
  ∀i∈I,L i≡X [ZMOD p]

omit [Fact p.Prime] in
theorem Single.diff (A:Single p L I X) (B:i∈I) (C:j∈I):
    L j-L i=p*(drop p X L j-drop p X L i):=by
  simp only [drop,mul_sub,Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (A j C).symm),
    Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (A i B).symm),sub_sub_sub_cancel_right]

theorem Single.free (A:Single p L I X) (B:i∈I) (C:j∈I):
    Gap p k 0 (drop p X L i,G i) (drop p X L j,G j) ↔ ∀t,¬Meet p k L G i j t:=by
  have P (u:ℕ):(p:ℤ)^u∣drop p X L j-drop p X L i ↔ (p:ℤ)^(u+1)∣L j-L i:=by
    rw [A.diff B C,pow_succ',Int.mul_dvd_mul_iff_left
      (Int.natCast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)]
  constructor
  · rintro ⟨u,U,T,V⟩ t H
    exact V (((show G j-G i≡t*(L j-L i) [ZMOD (p:ℤ)^k] from H).of_dvd
      (pow_dvd_pow _ U)).dvd_iff.mpr (dvd_mul_of_dvd_right ((P u).mp T) t))
  intro R
  have Q:¬(p:ℤ)^k∣G j-G i:=by
    intro N
    exact R 0 (by rw [Meet,zero_mul,Int.modEq_zero_iff_dvd];exact N)
  obtain ⟨u,U,T⟩:=order_below Q
  refine ⟨u,U,(P u).mpr ?_,T.2⟩
  by_contra Z
  obtain ⟨h,H,R₁⟩:=order_below Z
  obtain ⟨t,W⟩:=ratio R₁ ((pow_dvd_pow _ (show h≤u by omega)).trans T.1) k
  exact R t W

#print axioms Single.free

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
