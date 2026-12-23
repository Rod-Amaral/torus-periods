import TorusFiveChainGridEnd
import TorusFiveChainGridMode
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable (B:Board) {t r:ℤ}

theorem Board.stack (big:15≤B.size) (h:7≤(B.part 0 t).card)
    (both:8≤(B.part 0 t).card ∨ 0<(B.part 1 t).card) : False:=by
  obtain ⟨i,hi⟩:=card_pos.mp (by omega:0<(B.part 0 t).card)
  have g:=B.atLeast
  have E:0<(B.part 1 (2-t)).card:=by
    by_contra! p
    have q:∀k∈B.band 0,B.y k%4=t:=by
      intro k hk
      have u:=(B.part_mem _ _ _).mp hi
      rw [B.band_mem] at hk
      by_contra z
      have Y:B.y k%4=2-t:=by omega
      by_cases l:B.x k%2=0
      · have d:=card_pos.mpr (show (B.part 0 (2-t)).Nonempty from
          ⟨k,(B.part_mem _ _ _).mpr ⟨⟨hk,l⟩,Y⟩⟩)
        have w:=B.cap_part d
        rw [show 2-(2-t)=t by omega] at w
        omega
      have d:=card_pos.mpr (show (B.part 1 (2-t)).Nonempty from
        ⟨k,(B.part_mem _ _ _).mpr ⟨⟨hk,by omega⟩,Y⟩⟩)
      omega
    have z:=B.max_patch (B.band 0) (fun u hu v hv=>(q _ hu).trans (q _ hv).symm)
    unfold size at big
    omega
  obtain ⟨j,hj⟩:=card_pos.mp E
  obtain ⟨A,a,b,m,H,_,t1,_⟩:=B.anchor hi ((B.zone_mem _ _ _).mpr ((B.part_mem _ _ _).mp hj).1)
  rw [B.part_mem] at hi hj
  rw [show (B.y j-B.y i)%4=2 by omega] at b
  have L:=A.zone_limit (r:=0) (c:=0) (.inl rfl)
  have S:=A.bisect 0
  refine A.mode a b (by rwa [m]) (by rwa [H]) ?_ (by rwa [H,t1])
  unfold size at big m
  omega

theorem Board.spread (big:15≤B.size) (hr:r=0∨r=1)
    (both:8≤(B.part r t).card ∨ 0<(B.part (1-r) t).card) :
    (B.part r t).card≤6:=by
  by_contra! h
  rcases hr with rfl|rfl
  · rw [sub_zero] at both
    exact B.stack big h both
  let A:=B.move 1 0
  have x:A.part 0 t=B.part 1 t:=by
    ext i
    rw [A.part_mem,B.part_mem]
    change ((B.y i-0)%2=0 ∧ (B.x i-1)%2=0) ∧ (B.y i-0)%4=t ↔ _
    omega
  have y:A.part 1 t=B.part 0 t:=by
    ext i
    rw [A.part_mem,B.part_mem]
    change ((B.y i-0)%2=0 ∧ (B.x i-1)%2=1) ∧ (B.y i-0)%4=t ↔ _
    omega
  rw [sub_self] at both
  exact A.stack (by unfold size A;rw [B.move_band];exact big) (t:=t) (by rwa [x]) (by rwa [x,y])

theorem Board.halves (big:15≤B.size) (hr:r=0∨r=1) (u:7≤(B.zone 0 r).card)
    (n:(B.zone 0 r).card=8 ∨ (0<(B.part (1-r) 0).card ∧ 0<(B.part (1-r) 2).card)) :
    3≤(B.part r 0).card ∧ (B.part r 0).card≤4 ∧
    3≤(B.part r 2).card ∧ (B.part r 2).card≤4:=by
  have E:=B.split r
  have T:=B.atLeast
  have P:0<(B.part r 0).card:=by
    by_contra! h
    have g:=B.spread (t:=2) big hr (by omega)
    omega
  have Q:0<(B.part r 2).card:=by
    by_contra! h
    have g:=B.spread (t:=0) big hr (by omega)
    omega
  have a:=B.cap_part P
  have b:=B.cap_part Q
  rw [sub_zero] at a
  rw [sub_self] at b
  omega

theorem Board.no23 (V:Board) : False:=by
  obtain ⟨B,h,c⟩:=V.recenter
  have m:=B.high h c
  have z:B.size=(B.zone 0 0).card+(B.zone 0 1).card:=(B.bisect 0).symm
  have x:=B.zone_limit (r:=0) (c:=0) (.inl rfl)
  have p:=B.halves (r:=0) m (.inl rfl) (by omega) (by omega)
  have F:=B.split 0
  have q:=B.halves (r:=1) m (.inr rfl) (by omega) (by rw [sub_self];omega)
  have G:=B.split 1
  obtain ⟨t,a,b,d,e⟩:∃t:ℤ,(B.part 0 t).card=4 ∧ (B.part 0 (2-t)).card=4 ∧
      (B.part 1 (2-t)).card=4 ∧ 3≤(B.part 1 t).card:=by
    by_cases w:(B.part 1 2).card=4
    · exact ⟨0,by rw [sub_zero];omega⟩
    exact ⟨2,by rw [sub_self];omega⟩
  obtain ⟨i,hi⟩:=card_pos.mp (by omega:0<(B.part 0 t).card)
  obtain ⟨j,hj⟩:=card_pos.mp (by omega:0<(B.part 1 (2-t)).card)
  obtain ⟨A,o,u,s,P,Q,R,S⟩:=B.anchor hi ((B.zone_mem _ _ _).mpr ((B.part_mem _ _ _).mp hj).1)
  rw [B.part_mem] at hi hj
  rw [show (B.y j-B.y i)%4=2 by omega] at u
  exact A.mode_split o u (by rwa [s]) (by rwa [P]) (by rwa [Q]) (by rwa [S]) (by rwa [R])

#print axioms Board.no23
end

end Torus.Chain
