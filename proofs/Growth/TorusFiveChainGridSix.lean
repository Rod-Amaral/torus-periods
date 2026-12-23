import TorusFiveChainGridPivot
import TorusFiveChainGridNarrow
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable (B:Board) {i j k:I23} {t:ℤ}

theorem Board.At.member {B:Board} {x y:ℤ} (p:B.At i x y) (e:y%2=0) :
    i∈B.part (x%2) (y%4):=by
  rcases p with ⟨p,q⟩
  unfold Int.ModEq at p q
  rw [B.part_mem];omega

theorem Board.short_fail (t:ℤ) (i j k:I23) (big:6≤(B.part 0 0).card)
    (low:9≤(B.band 1).card) (mi:i∈B.part 0 0) (mk:k∈B.part 0 0)
    (mj:j∈B.part 1 t) (ik:i≠k) (z:B.key i=0)
    (done:narrowTest (B.key j) (B.key k)=true) : False:=by
  have stage:B.Stage true:=⟨fun _=>low,by simp⟩
  have hit:=B.records.1
  have ready:∀u∈B.part 0 0,B.Live true t u ∧ B.Go u harsh:=by
    intro u hu
    rw [B.part_mem] at hu
    exact ⟨⟨hu.1.1,by simp [hu.1.2,hu.2]⟩,hu.1.1,.inr (.inl ⟨rfl,low⟩)⟩
  have H : 4≤(((B.part 0 0).erase i).erase k).card:=by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ik.symm,mk⟩),card_erase_of_mem mi]
    omega
  obtain ⟨v,a,b⟩:=Agenda.batch .nil hit ready (by simp) 4 (((B.part 0 0).erase i).erase k) (fun u hu=>
    (mem_erase.mp (mem_erase.mp hu).2).2) H
  have D:∀u∈v,(u≠i ∧ u≠k ∧ B.x u%2=0):=by
    intro u hu
    have e:=(b u hu).resolve_right (by simp)
    obtain ⟨uk,g⟩:=mem_erase.mp e
    obtain ⟨ui,w⟩:=mem_erase.mp g
    exact ⟨ui,uk,((B.part_mem _ _ _).mp w).1.2⟩
  have s:=(B.part_mem _ _ _).mp mj
  have xi:=((B.part_mem _ _ _).mp mi).1.2
  have xk:=((B.part_mem _ _ _).mp mk).1.2
  have m:Seeds B true t v [(B.key i,harsh),(B.key j,0),(B.key k,harsh)] (i::j::k::v):=by
    have d:j≠k:=by rintro rfl;omega
    have g:i≠j:=by rintro rfl;omega
    refine .cons (ready i mi).1 (ready i mi).2 ?_ (.cons
      ⟨s.1.1,by simp [s.1.2,s.2]⟩ ⟨s.1.1,.inl rfl⟩ ?_ (.cons
        (ready k mk).1 (ready k mk).2 ?_ .nil))
    · simp [g,ik,show i∉v from fun h=>(D _ h).1 rfl]
    · simp [d,show j∉v from fun h=>by have:=D j h;omega]
    exact fun h=>(D k h).2.1 rfl
  rw [z] at m
  exact m.impossible stage a done

theorem Board.small_six (a:B.At i 0 0) (b:B.At j 1 t) (q:t=0∨t=2)
    (big:6≤(B.part 0 0).card) (low:9≤(B.band 1).card) : False:=by
  obtain ⟨k,hk,h⟩:=B.pivot b q (by omega)
  have ik:i≠k:=by
    rintro rfl
    obtain ⟨l,r⟩:=a
    unfold Int.ModEq at l r
    rcases q with rfl|rfl <;> norm_num at h <;> omega
  have P:=(B.part_mem _ _ _).mp hk
  let f:ℤ:=if (B.y k-t*B.x k)%8=4 then 4 else 8
  have E:B.y k-t*B.x k≡ f [ZMOD 2*f]:=by
    unfold f Int.ModEq
    rcases q with rfl|rfl <;> norm_num at h ⊢ <;> split <;> omega
  obtain ⟨A,u,z,jj,w⟩:=tune_mod a b (by omega) k f E
  refine A.short_fail t i j k (by rw [u.part];exact big) (by rw [u.band];exact low)
    (z.member rfl) (by rw [u.part];exact hk) ?_ ik z.key ?_
  · rcases q with rfl|rfl <;> exact jj.member rfl
  rw [jj.key,w.key]
  rcases q with rfl|rfl
  · have F:f=4 ∨ f=8:=by unfold f;split <;> omega
    rcases F with e|e
    · have R:B.x k%f=0 ∨ B.x k%f=2:=by rw [e];omega
      rcases R with r|r <;> rw [r,e]
      · exact small_1_128
      exact small_1_130
    have R:B.x k%f=0 ∨ B.x k%f=2 ∨ B.x k%f=4 ∨ B.x k%f=6:=by rw [e];omega
    rcases R with r|r|r|r <;> rw [r,e]
    · exact small_1_256
    · exact small_1_258
    · exact small_1_260
    exact small_1_262
  norm_num at h
  have e:f=4:=by unfold f;split <;> omega
  have R:B.x k%f=0 ∨ B.x k%f=2:=by rw [e];omega
  rcases R with r|r <;> rw [r,e]
  · exact small_65_128
  exact small_65_258

#print axioms Board.small_six
end

end Torus.Chain
