import TorusFiveArborOrbitRayCapture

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

noncomputable def rest (f:I→Point) (A:ZMod m→Finset (XY p)) (x:ZMod m):Finset I:=
  univ\discard f A x

omit [Fact p.Prime] in
theorem Multi.rest_size (h:Multi m n p d f)
    (L:(discard f A x).card≤8*m):
    m*(p+1)≤(rest f A x).card+(d+8*m):=by
  have E:=card_sdiff_add_card_eq_card (subset_univ (discard f A x))
  rw [card_univ] at E
  have :=h.size
  unfold rest
  omega

theorem Multi.rest_section (h:Multi m n p d f) (D:separation m p d)
    (L:(discard f A x).card≤8*m) (y:M):
    4<(part (rest f A x) (base m f) y).card:=by
  have B:=lost_multi (p:=p) _ (base m f) (h.rest_size L) (fun c=>by
    apply le_trans _ (h.column c).1
    exact card_le_card (fun i a=>mem_part.mpr ⟨mem_univ _,(mem_part.mp a).2⟩)) y
  have :=D.small
  have :=NeZero.pos m
  omega

omit [Fact p.Prime] in
theorem rest_spot {i:I} (H:i∈rest f A x) (U:projection p f i∈A x)
    (Y:projection p f i∈A y):A y=A x:=by
  by_contra v
  exact (mem_sdiff.mp H).2 (mem_filter.mpr ⟨mem_univ _,mem_disputes.mpr ⟨U,y,v,Y⟩⟩)

theorem Multi.rest_colors (h:Multi m n p d f) (T:Atlas m p d f A) (D:separation m p d)
    (L:(discard f A x).card≤8*m) (V:A y≠A x):
    (∃i∈rest f A x,projection p f i∈A x) ∧ (∃j∈rest f A x,projection p f j∉A x):=by
  constructor
  · obtain ⟨i,H⟩:=card_pos.mp (lt_trans (by decide:0<4) (h.rest_section D L x))
    obtain ⟨U,E⟩:=mem_part.mp H
    exact ⟨i,U,by rw [←E];exact T.maps i⟩
  obtain ⟨j,H⟩:=card_pos.mp (lt_trans (by decide:0<4) (h.rest_section D L y))
  obtain ⟨U,E⟩:=mem_part.mp H
  exact ⟨j,U,fun B=>V (rest_spot U B (by rw [←E];exact T.maps j))⟩

end Torus.Near
