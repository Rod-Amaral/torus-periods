import TorusFiveArborOffsetClear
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

def Realizes (p k h a b c:ℕ) [Fact p.Prime]:Prop:=
  ∃(ι:Type) (F G:ι→ℤ) (I J K E:Finset ι) (δ:ZMod p),
    Three p k h F G E I J K δ ∧ I.card=a ∧ J.card=b ∧ K.card=c

theorem achieve (H:0<h) (A:0<a₁) (AA:a₁≤p^k)
    (V:Rounded p k (units p h a₁) a₂ a₃):Realizes p k h a₁ a₂ a₃:=by
  obtain ⟨d,D,M⟩:=units_rounded V A
  have P:¬(p:ℤ)∣1:=by
    simp only [←Nat.cast_one (R:=ℤ),Int.natCast_dvd_natCast]
    exact (Fact.out:p.Prime).not_dvd_one
  have Q:¬(p:ℤ)∣1-(p:ℤ)^h:=by
    intro N
    exact P ((sub_add_cancel 1 ((p:ℤ)^h)) ▸ dvd_add N (dvd_pow_self _ H.ne'))
  obtain ⟨W,W₂⟩:=Pencil.inverse Q k
  have:=Nat.zero_le ((a₁-1)/p^(h+d))
  have:=Nat.zero_le ((a₂-1)/p^d)
  have:=Nat.zero_le ((a₃-1)/p^d)
  have T:=clear D W₂ M AA (Build.upper D (by omega)) (Build.upper D (by omega))
  refine ⟨_,_,_,band (-1) a₁,band 0 a₂,band 1 a₃,_,1,
    ⟨T,H,one_ne_zero,subset_union_left,subset_union_left.trans subset_union_right,
      subset_union_right.trans subset_union_right,?_,?_,?_,?_,?_⟩,
    Build.count _ _,Build.count _ _,Build.count _ _⟩
  · intro x X
    simpa [col,(mem_band.mp X).1] using P
  · intro x X
    simp [col,(mem_band.mp X).1]
  · intro x X
    norm_num [col,(mem_band.mp X).1]
  · intro x X
    simp [col,(mem_band.mp X).1,remDigit]
  intro x X
  have Z:((p:ℤ)^h)≠0:=pow_ne_zero _ (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
  norm_num [col,(mem_band.mp X).1,remDigit,Int.ediv_self Z]

theorem exact_sizes (H:0<h) (A:0<a₁) (B:0<a₂) (C:0<a₃):
    Realizes p k h a₁ a₂ a₃ ↔ a₁≤p^k ∧ Rounded p k (units p h a₁) a₂ a₃:=by
  refine ⟨?_,fun W=>achieve H A W.1 W.2⟩
  rintro ⟨ι,F,G,I,J,K,E,δ,P,rfl,rfl,rfl⟩
  exact ⟨reserve (Nat.zero_add k).symm P.clear P.fst P.snd (card_pos.mp B)
    (P.low.apart P.mid H) (origin _ _ _ 0 0) (origin _ _ _ 0 0),
    P.round (card_pos.mp A) (card_pos.mp B) (card_pos.mp C)⟩

#print axioms achieve
#print axioms exact_sizes

end Forge

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
