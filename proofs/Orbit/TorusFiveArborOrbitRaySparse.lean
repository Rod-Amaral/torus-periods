import TorusFiveArborOrbitRayAlong

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I]  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

local notation "M" => ZMod m

def Sparse (m q p d:ℕ) (f:I→Point):Prop:=
  ∀a b:ℤ,2*loadAt m q univ f a b + 2*(m*(m+d)) < p+2

omit [Fact q.Prime] [Fact p.Prime] in
theorem band_size (m q p:ℕ) (f:I→Point) (a b:ℤ):
    (band m q p f a b).card≤loadAt m q univ f a b:=card_image_le

omit [Fact p.Prime] in
theorem scene_dispute (q:ℕ) [NeZero q] (a b:ℤ):
    apartSet (scene p f (a:M)) (scene p f (b:M))⊆
      univ.biUnion (fun c:ZMod q=>apartSet (band m q p f a c.val) (band m q p f b c.val)):=by
  have E (i:I) (x:ℤ) (hx:i∈stripe f (x:M)) :
      projection p f i∈band m q p f x ((f i).2:ZMod q).val:=by
    apply mem_image.mpr
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(ZMod.intCast_eq_intCast_iff ..).mp (mem_part.mp hx).2,
      by rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]⟩,rfl⟩
  have B (x y:ℤ):band m q p f x y⊆scene p f (x:M):=by
    apply image_mono
    intro i hi
    exact mem_part.mpr ⟨mem_univ _,(ZMod.intCast_eq_intCast_iff ..).mpr (mem_filter.mp hi).2.1⟩
  intro z hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨u,v⟩:=mem_sdiff.mp h
    obtain ⟨i,hi,rfl⟩:=mem_image.mp u
    exact mem_biUnion.mpr ⟨(f i).2,mem_univ _,mem_union_left _
      (mem_sdiff.mpr ⟨E i a hi,fun g=>v (B b _ g)⟩)⟩
  obtain ⟨u,v⟩:=mem_sdiff.mp h
  obtain ⟨i,hi,rfl⟩:=mem_image.mp u
  exact mem_biUnion.mpr ⟨(f i).2,mem_univ _,mem_union_right _
    (mem_sdiff.mpr ⟨E i b hi,fun g=>v (B a _ g)⟩)⟩

variable [NeZero m] (H:Multi m n p d f)
include H

theorem single_bound (ho:2<q) (R:r*q^k=m) {a a':ℤ} (e:a ≡ a' [ZMOD r])
    (b:ℤ) (G:Sparse m q p d f):
    (apartSet (band m q p f a b) (band m q p f a' b)).card≤2*(m*(m+d)):=by
  let w:=(apartSet (band m q p f a b) (band m q p f a' b)).card
  have B:=all_projections H ho R e b
  change w*(p+2-w)≤m*(m+d)*(p+1) at B
  change w≤_
  have C:=apart_count (band m q p f a b) (band m q p f a' b)
  change w+_=_ at C
  have I₁:=band_size m q p f a b
  have I₂:=band_size m q p f a' b
  have F₁:=G a b
  have F₂:=G a' b
  by_contra! L
  have u:2*(m*(m+d))<p+2-w:=by omega
  have s:2*(m*(m+d))*(p+1)<2*(w*(p+2-w)):=by
    rcases le_total w (p+2-w) with t|t
    · exact (Nat.mul_lt_mul_of_pos_right L (show 0<p+1 by omega)).trans_le
        (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ (by omega))
    · exact (Nat.mul_lt_mul_of_pos_right u (show 0<p+1 by omega)).trans_le
        (by rw [mul_comm (p+2-w),←mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  rw [mul_assoc 2] at s
  omega

end
end Torus.OrbitRay
