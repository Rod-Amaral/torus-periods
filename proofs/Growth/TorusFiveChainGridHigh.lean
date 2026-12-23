import TorusFiveChainGridSix
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable (B:Board) {i j:I23}

theorem Board.move_band (x y:ℤ) :
    (B.move x y).band 0=B.band (y%2):=by
  ext j
  rw [Board.band_mem,Board.band_mem]
  change (B.y j-y)%2=0 ↔ _
  omega

theorem Board.move_zone (x y:ℤ) :
    (B.move x y).zone 0 0=B.zone (y%2) (x%2):=by
  ext j
  rw [Board.zone_mem,Board.zone_mem]
  change (B.y j-y)%2=0 ∧ (B.x j-x)%2=0 ↔ _
  omega

theorem Board.recenter (B:Board) : ∃A:Board,12≤A.size ∧ A.size≤2*(A.zone 0 0).card:=by
  obtain ⟨y,h⟩ : ∃y:ℤ,12≤(B.band (y%2)).card:=by
    have e:=B.sum
    by_cases q:12≤(B.band 0).card
    · exact ⟨0,q⟩
    exact ⟨1,by change 12≤(B.band 1).card;omega⟩
  have g:=B.bisect (y%2)
  by_cases q:(B.band (y%2)).card≤2*(B.zone (y%2) 0).card
  · exact ⟨B.move 0 y,by rw [size,B.move_band];exact h,by rw [size,B.move_band,B.move_zone];exact q⟩
  refine ⟨B.move 1 y,by rw [size,B.move_band];exact h,?_⟩
  rw [size,B.move_band,B.move_zone]
  change _≤2*(B.zone _ 1).card
  omega

theorem Board.anchor {t:ℤ} (hi:i∈B.part 0 t) (hj:j∈B.zone 0 1) :
    ∃A:Board,A.At i 0 0 ∧ A.At j 1 ((B.y j-B.y i)%4) ∧ A.size=B.size ∧
      A.part 0 0=B.part 0 t ∧ A.part 0 2=B.part 0 (2-t) ∧
      A.part 1 0=B.part 1 t ∧ A.part 1 2=B.part 1 (2-t):=by
  let C:=B.move (B.x i) (B.y i)
  rw [B.part_mem] at hi
  rw [B.zone_mem] at hj
  have ori:C.At i 0 0:=by constructor <;> simp [C,Board.x,Board.y,Board.move]
  have x:C.x j%2=1:=by change (B.x j-B.x i)%2=1;omega
  obtain ⟨A,g,o,k⟩:=C.frame ori x ((B.y j-B.y i)%4) rfl
  refine ⟨A,o,k,?_,?_,?_,?_,?_⟩
  · unfold size;rw [g.band,B.move_band,hi.1.1]
  all_goals
    rw [g.part]
    ext l
    rw [C.part_mem,B.part_mem]
    change ((B.y l-B.y i)%2=0 ∧ (B.x l-B.x i)%2=_) ∧ (B.y l-B.y i)%4=_ ↔ _
    omega

theorem Board.high (big:12≤B.size) (ge:B.size≤2*(B.zone 0 0).card) : 15≤B.size:=by
  by_contra! h
  have a:=B.zone_limit (r:=0) (c:=0) (.inl rfl)
  have b:=B.bisect 0
  have c:=B.split 0
  have z:=B.sum
  unfold size at big ge h
  have l:0<(B.part 0 0).card→(B.band 1).card+2*(B.part 0 2).card≤16:=
    fun u=>B.cap_part u
  have r:0<(B.part 0 2).card→(B.band 1).card+2*(B.part 0 0).card≤16:=
    fun u=>by simpa using B.cap_part u
  obtain ⟨t,mt⟩ : ∃t:ℤ,6≤(B.part 0 t).card:=by
    by_cases e:6≤(B.part 0 0).card
    · exact ⟨0,e⟩
    exact ⟨2,by omega⟩
  obtain ⟨i,hi⟩:=card_pos.mp (by omega:0<(B.part 0 t).card)
  obtain ⟨j,hj⟩:=card_pos.mp (by omega:0<(B.zone 0 1).card)
  obtain ⟨A,mi,mj,s,y,_⟩:=B.anchor hi hj
  have o:=A.sum
  unfold size at s
  rw [B.part_mem] at hi
  rw [B.zone_mem] at hj
  exact A.small_six mi mj (by omega) (by rwa [y]) (by omega)

#print axioms Board.high
end

end Torus.Chain
