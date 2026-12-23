import TorusFiveArborStretchSiblings
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

namespace Stretch
open Torus.Pencil.Arbor.Depth.Orders
variable {x₀ y₀ v₁:ℕ}

open Torus.Compression.SquareNine

theorem few (ha:0<a) (H:Feasible 3 (a+1) (a+(d+1)+2) z)
    (Q:Common 3 a d z):Few 3 a d z:=by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  intro x y o ij il jl J L
  let c:=x.val%3^b
  have I:c<3^b:=Nat.mod_lt _ (by positivity)
  have W:Feasible 3 (b+2) (b+1+d+3) z:=by
    rw [show b+1+d+3=b+1+(d+1)+2 by omega]
    exact H
  have N:=nine W I (z x.val)
  have P:fiber z b (b+1+d) c (z x.val)=univ:=by
    apply eq_univ_of_forall
    intro t
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have B:c+3^b*t.val<3^(b+2):=Rows.below (p:=3) (a:=b) (k:=2) ⟨c,I⟩ t
    have G:x.val≡c+3^b*t.val [MOD 3^b]:=(Nat.mod_modEq _ _).symm.trans
      (same (p:=3) (a:=b) (k:=2) ⟨c,I⟩ t)
    have V (y:Fin (3^(b+1))) (M:y.val≡c+3^b*t.val [MOD 3^(b+1)]):
        z (c+3^b*t.val)≡z y.val [ZMOD (3:ℤ)^(b+1+d)]:=
      (Int.modEq_iff_dvd.mpr (Q _ y.isLt _ B M)).symm
    rcases siblings ij il jl (mod_nat.mp J.1) (mod_nat.mp L.1) _ G with M|M|M
    · exact V x M
    · exact (V y M).trans (Int.modEq_iff_dvd.mpr J.2).symm
    exact (V o M).trans (Int.modEq_iff_dvd.mpr L.2).symm
  rw [P,card_univ,Fintype.card_fin] at N
  omega

theorem forced (odd:2<p) (H:Feasible p (a+1) n z)
    (Q:Common p a d z) (R:Apart p a d z) (F:Few p a d z)
    (ij:x≠y) (il:x≠o) (jl:y≠o)
    (L:Line (p^a) (p^(a+d)) (Rows.graph p a z x) (Rows.graph p a z y) (Rows.graph p a z o)):
    FixedClass p a (a+(d+1)) z x.val:=by
  by_contra N
  rcases farOr p a (Rows.graph p a z x) (Rows.graph p a z y) (Rows.graph p a z o)
    with ⟨_,_,E⟩|⟨_,_,E⟩|⟨B,_⟩
  · obtain ⟨I,J⟩:=two odd H Q R N ij il jl L E
    exact F _ _ _ ij il jl I J
  · obtain ⟨I,J⟩:=two odd H Q R N il ij jl.symm (swap L) E
    exact F _ _ _ ij il jl J I
  exact distinct ij B

#print axioms few
#print axioms forced

end Stretch

end Column

end Repair

end Torus.Compression
