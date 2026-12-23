import TorusFiveArborOrbitRayScarce

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [NeZero m]
variable {A:ZMod m→Finset (XY p)} {x y:ZMod m}

def discard (f:I→Point) (A:ZMod m→Finset (XY p)) (x:ZMod m):Finset I:=
  univ.filter fun i=>projection p f i∈disputes A x

theorem Multi.discard_cell (h:Multi m n p d f) (T:Atlas m p d f A) (D:129*d+257≤p)
    (x y:M):(part (discard f A x) (base m f) y).card≤
      4+if A y=A x then (univ.image A).card*4 else 0:=by
  let V:=part (discard f A x) (base m f) y
  have E:V⊆stripe f y:=fun i h=>mem_part.mpr ⟨mem_univ _,(mem_part.mp h).2⟩
  have R:Set.InjOn (projection p f) ↑V:=(card_image_iff.mp
    (show ((stripe f y).image (projection p f)).card=(stripe f y).card
      from (h.rows y).2.1)).mono (coe_subset.mpr E)
  have U:V.image (projection p f)⊆disputes A x:=by
    intro w W
    obtain ⟨i,H,rfl⟩:=mem_image.mp W
    exact (mem_filter.mp (mem_part.mp H).1).2
  rw [←card_image_of_injOn R]
  split
  · exact ((card_le_card U).trans (T.disputes_bound D x)).trans (Nat.le_add_left _ _)
  rename_i e
  have Z:V.image (projection p f)⊆A x∩A y:=by
    intro w W
    refine mem_inter.mpr ⟨(mem_disputes.mp (U W)).1,?_⟩
    obtain ⟨i,H,rfl⟩:=mem_image.mp W
    rw [←(mem_part.mp H).2]
    exact T.maps i
  exact (card_le_card Z).trans (T.four D (Ne.symm e))

theorem Multi.discard_small (h:Multi m n p d f) (T:Atlas m p d f A) (D:129*d+257≤p):
    ∃x:ZMod m,(discard f A x).card≤8*m:=by
  obtain ⟨x,R⟩:=scarce A
  have E:=sum_le_sum (s:=univ) (fun y _=>h.discard_cell T D x y)
  rw [total,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,←sum_filter,
    sum_const,smul_eq_mul] at E
  have B:=Nat.mul_le_mul_right 4 R
  rw [mul_comm (univ.image A).card,mul_assoc] at B
  unfold tag at B
  exact ⟨x,by omega⟩

end Torus.Near
