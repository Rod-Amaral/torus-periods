import TorusFiveArborOrbitRayFixedAtlas

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [Fact q.Prime] {A:ZMod (q^a)→Finset (XY p)} {x y:ZMod (q^a)}

theorem Multi.atlas_equal (ha:0<a) (h:Multi (q^a) (q^k) p d f)
    (T:Atlas (q^a) p d f A) (D:separation (q^a) p d) (x y:Q):A x=A y:=by
  obtain ⟨u,L⟩:=h.discard_small T D.1
  have B (v:Q):A v=A u:=by
    by_contra V
    have same:=h.color_fix ha T D L V k
    have upper:(rest f A u).card≤p+1:=by
      refine (h.section _ ?_).1
      intro i hi l hl w hw
      exact ⟨(f l).1-(f i).1,(f w).1-(f i).1,1,0,by simp,
        by simpa using (same l hl i hi).sub_right (f i).2,
        by simp,by simpa using (same w hw i hi).sub_right (f i).2⟩
    have R:=h.rest_size L
    have Y:2≤q^a:=(Tree.prime q).two_le.trans (Nat.le_self_pow ha.ne' _)
    have :=Nat.mul_le_mul_right (p+1) Y
    have :=D.small
    omega
  exact (B x).trans (B y).symm

theorem Multi.primary (ha:0<a) (h:Multi (q^a) (q^k) p d f)
    (D:separation (q^a) p d) (Y:OrbitRay.Closed S) (B:scene p f x⊆S) (y:Q):
    scene p f y⊆S:=by
  obtain ⟨A,T⟩:=h.atlas D.1
  have X₁ (x:Q):scene p f x⊆A x:=by
    intro w W
    obtain ⟨i,H,rfl⟩:=mem_image.mp W
    rw [←(mem_part.mp H).2]
    exact T.maps i
  have V:A x=S:=by
    by_contra e
    obtain ⟨_,L,Z⟩:=h.rows x
    have U:=D.1
    have R:=card_le_card B
    have J:=(T.closed x).four Y (T.many x) (by omega) U e
    have :=card_le_card (subset_inter (X₁ x) B)
    omega
  rw [←V,h.atlas_equal ha T D x y]
  exact X₁ y

end Torus.Near
