import TorusFiveArborMajorityLine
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

theorem meet (N:¬(p:ℤ)∣W) (P:p^k<S.card+T₀.card) (R:ℤ):
    ∃s∈S,∃t∈T₀,(t.val:ℤ)≡R+W*s.val [ZMOD (p:ℤ)^k]:=by
  let f:ZMod (p^k)→ZMod (p^k):=fun i=>R+W*i
  obtain ⟨u,Q⟩:=Pencil.inverse N k
  have K:(W:ZMod (p^k))*↑u=1:=by
    rw [←Int.cast_mul,←Int.cast_one, ZMod.intCast_eq_intCast_iff,Int.natCast_pow]
    simpa [mul_comm] using Q
  have F:Function.Injective f:=by
    intro i j H
    have B:=congrArg (fun x:ZMod (p^k)=>x*↑u) (add_left_cancel H)
    simpa [mul_right_comm (W:ZMod (p^k)) _ (u:ZMod (p^k)),K] using B
  have C:=card_union_add_card_inter (S.image f) T₀
  rw [card_image_of_injective S F] at C
  have B:((S.image f)∪T₀).card≤p^k:=by simpa only [ZMod.card] using card_le_univ (S.image f ∪ T₀)
  obtain ⟨t,M⟩:=card_pos.mp (show 0<(S.image f ∩ T₀).card by omega)
  obtain ⟨L,J⟩:=mem_inter.mp M
  obtain ⟨s,I,rfl⟩:=mem_image.mp L
  refine ⟨s,I,_,J,?_⟩
  rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff]
  simp [f]

theorem affine (N:¬(p:ℤ)∣W) (P:p^k<S.card+T₀.card)
    (Q:U≡W*X [ZMOD (p:ℤ)^a]):
    ∃s∈S,∃t∈T₀,U+(p:ℤ)^a*t.val≡W*(X+p^a*s.val) [ZMOD (p:ℤ)^(a+k)]:=by
  obtain ⟨R,H⟩:=Int.modEq_iff_dvd.mp Q
  obtain ⟨s,I,t,J,L⟩:=meet N P R
  refine ⟨s,I,t,J,?_⟩
  rw [Int.modEq_iff_dvd,pow_add]
  have B:=mul_dvd_mul_left ((p:ℤ)^a) (Int.modEq_iff_dvd.mp L)
  convert B using 1
  linear_combination H

#print axioms affine

end Majority

end Pivot

end Torus.Compression
