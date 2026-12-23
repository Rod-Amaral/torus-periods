import TorusFiveChainGridCodeslope
import TorusFiveChainGridRow
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable {B:Board} {l:List I23} {xs:List (ℕ×ℕ)} {i j k:I23} {u:Finset I23}

theorem Agenda.routes (tail:Agenda B false 0 xs l) (odd:∀v∈l,v∈B.zone 0 1)
    (sub:u⊆B.part 0 0) (ts:List ℕ) (nd:ts.Nodup) (lt:∀t∈ts,t<8)
    (all:∀t∈ts,t∈u.image (fun i=>label (B.key i))) :
    ∃v,Agenda B false 0 ((ts.map fun t=>(slopeCode t,0))++xs) v ∧
       ∀p∈v,(p∈u ∧ label (B.key p)∈ts) ∨ p∈l:=by
  induction ts with
  | nil => exact ⟨l,tail,fun _ e=>.inr e⟩
  | cons t ts ih =>
    obtain ⟨a,b⟩:=List.nodup_cons.mp nd
    obtain ⟨v,q,r⟩:=ih b (fun x hx=>lt x (List.mem_cons_of_mem _ hx))
      (fun x hx=>all x (List.mem_cons_of_mem _ hx))
    obtain ⟨i,hi,lab⟩:=mem_image.mp (all t List.mem_cons_self)
    have h:=(B.part_mem _ _ _).mp (sub hi)
    have m:=lt _ List.mem_cons_self
    have d:∀j∈v,(slopeCode t).testBit (B.key j)=false:=by
      intro j hj
      by_contra e
      simp only [Bool.not_eq_false] at e
      obtain ⟨w,z⟩:=(B.code _ m).1.mp e
      rcases r j hj with g|g
      · exact a (z ▸ g.2)
      have x:=(B.zone_mem _ _ _).mp (odd _ g)
      rw [B.part_mem] at w
      omega
    have y:∀j∈B.band 1,(slopeCode t).testBit (B.key j)=false:=by
      intro j hj
      by_contra e
      simp only [Bool.not_eq_false] at e
      have W:=(B.part_mem _ _ _).mp ((B.code j m).1.mp e).1
      rw [B.band_mem] at hj
      omega
    have signal:=(B.code i m).1.mpr ⟨sub hi,lab⟩
    refine ⟨i::v,.cons ⟨h.1.1,by simp⟩ ⟨h.1.1,.inl rfl⟩ signal ?_
      (fun j hj=>.inl (d j hj)) y q,?_⟩
    · exact fun g=>Bool.false_ne_true ((d i g).symm.trans signal)
    intro w hw
    rcases List.mem_cons.mp hw with rfl|e
    · exact .inl ⟨hi,List.mem_cons.mpr (.inl lab)⟩
    exact (r _ e).imp_left fun w=>⟨w.1,List.mem_cons_of_mem _ w.2⟩

def Board.rest (B:Board) (i k:I23) := ((B.part 0 0).erase i).erase k
def Board.labels (B:Board) (i k:I23) := (B.rest i k).image (fun j=>label (B.key j))

structure Uniform (B:Board) (i j k:I23) : Prop where
  big:15≤B.size
  zero:B.At i 0 0
  one:B.At j 1 2
  norm:B.At k 0 4 ∨ B.At k 2 8

theorem Uniform.key (g:Uniform B i j k) : B.key k=128 ∨ B.key k=258:=by
  rcases g.norm with e|e
  · exact .inl e.key
  exact .inr e.key

theorem Uniform.have_first (g:Uniform B i j k) : i∈B.part 0 0:=g.zero.member rfl
theorem Uniform.have_second (g:Uniform B i j k) : k∈B.part 0 0:=by
  rcases g.norm with h|h <;> exact h.member rfl
theorem Uniform.have_odd (g:Uniform B i j k) : j∈B.part 1 2:=g.one.member rfl
theorem Uniform.ne (g:Uniform B i j k) : i≠k:=by
  have E:B.key i=0:=g.zero.key
  have F:=g.key
  rintro rfl;omega

theorem Uniform.label_card (g:Uniform B i j k) :
    (B.labels i k).card=(B.part 0 0).card-2:=by
  have h:B.rest i k ⊆ B.part 0 0:=
    fun _ e=>(mem_erase.mp (mem_erase.mp e).2).2
  have f:Set.InjOn (fun j=>label (B.key j)) (B.rest i k: Set I23):=
    fun _ a _ b e=>B.distinct g.one (h a) (h b) e
  rw [Board.labels,card_image_of_injOn f,Board.rest,card_erase_of_mem
    (mem_erase.mpr ⟨g.ne.symm,g.have_second⟩),card_erase_of_mem g.have_first]
  omega

theorem Uniform.label_sub (g:Uniform B i j k) :
    B.labels i k ⊆ (rayList (B.key k)).toFinset:=by
  intro u hu
  obtain ⟨p,hp,rfl⟩:=mem_image.mp hu
  obtain ⟨pk,x⟩:=mem_erase.mp hp
  obtain ⟨pi,y⟩:=mem_erase.mp x
  have a:label (B.key p)≠label (B.key i):=fun e=>pi (B.distinct g.one y g.have_first e)
  have b:label (B.key p)≠label (B.key k):=fun e=>pk (B.distinct g.one y g.have_second e)
  have z:B.key i=0:=g.zero.key
  have l:label (B.key p)<8:=by unfold label;omega
  rw [z,show label 0=0 by decide] at a
  rcases g.key with e|e
  · rw [e,show label 128=7 by decide] at b
    rw [e];simp [rayList];omega
  rw [e,show label 258=1 by decide] at b
  rw [e];simp [rayList];omega

#print axioms Uniform.label_sub
end

end Torus.Chain
