import TorusFiveChainGridRoute
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section
variable {B:Board} {i j k:I23}

theorem Uniform.game (g:Uniform B i j k) (us:List ℕ)
    (dups:us.Nodup) (seen:∀t∈us,t∈B.labels i k)
    {w:Finset I23} {m:ℕ} (width:∀v,m.testBit (B.key v)=true ↔ v∈w) (area:w⊆B.zone 0 1)
    (n:ℕ) (size:n≤(w.erase j).card)
    (test:start false [(0,0),(65,0),(B.key k,0)]
      ((us.map fun t=>(slopeCode t,0))++List.replicate n (m,0)) [] fullBits=true) : False:=by
  have E:∀v∈w,B.Live false 0 v ∧ B.Go v 0:=by
    intro v h
    have q:=((B.zone_mem _ _ _).mp (area h)).1
    exact ⟨⟨q,by simp⟩,q,.inl rfl⟩
  obtain ⟨v,a,b⟩:=Agenda.block .nil width E (by simp) n (w.erase j) (erase_subset _ _) size
  have h:∀p∈v,p∈B.zone 0 1:=fun p hp=>area (mem_erase.mp ((b p hp).resolve_right (by simp))).2
  have sub:B.rest i k ⊆ B.part 0 0:=fun _ e=>(mem_erase.mp (mem_erase.mp e).2).2
  have lim:∀t∈us,t<8:=by
    intro t ht
    obtain ⟨p,_,rfl⟩:=mem_image.mp (seen t ht)
    unfold label
    omega
  obtain ⟨l,G,R⟩:=a.routes h sub us dups lim seen
  have x:=((B.part_mem _ _ _).mp g.have_first).1
  have y:=((B.part_mem _ _ _).mp g.have_odd).1
  have z:=((B.part_mem _ _ _).mp g.have_second).1
  have avoid:∀p∈l,p≠i ∧ p≠j ∧ p≠k:=by
    intro p hp
    rcases R p hp with e|e
    · obtain ⟨pk,r⟩:=mem_erase.mp e.1
      obtain ⟨pi,w⟩:=mem_erase.mp r
      rw [B.part_mem] at w
      exact ⟨pi,by rintro rfl;omega,pk⟩
    have X:=(B.zone_mem _ _ _).mp (h p e)
    exact ⟨by rintro rfl;omega,(mem_erase.mp ((b p e).resolve_right (by simp))).1,
      by rintro rfl;omega⟩
  have sg:Seeds B false 0 l [(B.key i,0),(B.key j,0),(B.key k,0)] (i::j::k::l):=by
    refine .cons ⟨x.1,by simp⟩ ⟨x.1,.inl rfl⟩ ?_ (.cons
      ⟨y.1,by simp⟩ ⟨y.1,.inl rfl⟩ ?_ (.cons ⟨z.1,by simp⟩ ⟨z.1,.inl rfl⟩ ?_ .nil))
    · simp [show i≠j by rintro rfl;omega,g.ne, show i∉l from fun e=>(avoid i e).1 rfl]
    · simp [show j≠k by rintro rfl;omega,show j∉l from fun e=>(avoid j e).2.1 rfl]
    exact fun e=>(avoid k e).2.2 rfl
  rw [show B.key i=0 from g.zero.key,show B.key j=65 from g.one.key] at sg
  rw [List.append_nil] at G
  exact sg.impossible ⟨by simp,fun _=>g.big⟩ G test

theorem Uniform.full (g:Uniform B i j k) (a:8≤(B.part 0 0).card) (b:7≤(B.zone 0 1).card) : False:=by
  have h: (rayList (B.key k)).toFinset.card=6:=by rcases g.key with e|e <;> rw [e] <;> decide
  have all:B.labels i k=(rayList (B.key k)).toFinset:=
    eq_of_subset_of_card_le g.label_sub (by rw [g.label_card];omega)
  have miss:4≤((B.zone 0 1).erase j).card:=by
    rw [card_erase_of_mem ((B.zone_mem _ _ _).mpr ((B.part_mem _ _ _).mp g.have_odd).1)]
    omega
  refine g.game (rayOrder (B.key k)) ?_ ?_ B.whole (Subset.refl _) 4 miss ?_
  · rcases g.key with e|e <;> rw [e] <;> decide
  · rw [all]
    rcases g.key with e|e <;> rw [e] <;> simp [rayOrder,rayList]
  change fullRow (B.key k)=true
  rcases g.key with e|e
  · rw [e];exact first_row
  rw [e];exact second_row

#print axioms Uniform.full
end

end Torus.Chain
