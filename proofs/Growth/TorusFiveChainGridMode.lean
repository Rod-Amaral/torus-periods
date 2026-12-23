import TorusFiveChainGridGame
import TorusFiveChainGridShortRow
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable {B:Board} {i j k:I23}

theorem Uniform.short (g:Uniform B i j k) (a:(B.part 0 0).card=7)
    (b:0<(B.part 1 0).card) : False:=by
  let L:=rayList (B.key k)
  have h:L.toFinset.card=6:=by unfold L;rcases g.key with e|e <;> rw [e] <;> decide
  have E:(B.labels i k).card=5:=by rw [g.label_card,a]
  obtain ⟨q,hq,nq⟩:=exists_mem_notMem_of_card_lt_card
    (show (B.labels i k).card<L.toFinset.card by omega)
  have qL:=List.mem_toFinset.mp hq
  have F:B.labels i k=L.toFinset.erase q:=by
    apply eq_of_subset_of_card_le
    · intro t ht
      exact mem_erase.mpr ⟨by rintro rfl;contradiction,g.label_sub ht⟩
    rw [card_erase_of_mem hq,h,E]
  have no:j∉B.part 1 0:=by
    have e:=(B.part_mem _ _ _).mp g.have_odd
    rw [B.part_mem];omega
  have d:L.Nodup:=by unfold L;rcases g.key with e|e <;> rw [e] <;> decide
  refine g.game (L.erase q) (d.erase _) ?_ B.records.2.2.1 ?_ 1 ?_ ?_
  · intro t ht
    rw [F]
    exact mem_erase.mpr ⟨fun e=>by subst t;exact (List.Nodup.not_mem_erase d) ht,
      List.mem_toFinset.mpr (List.mem_of_mem_erase ht)⟩
  · exact fun _ e=>((B.zone_mem _ _ _).mpr ((B.part_mem _ _ _).mp e).1)
  · rwa [erase_eq_of_notMem no]
  exact all_short _ _ g.key qL

theorem Board.mode (B:Board) (z:B.At i 0 0) (o:B.At j 1 2) (m:15≤B.size)
    (a:7≤(B.part 0 0).card) (b:7≤(B.zone 0 1).card)
    (more:8≤(B.part 0 0).card ∨ 0<(B.part 1 0).card) : False:=by
  obtain ⟨k,hk,h⟩:=B.pivot o (.inr rfl) (by omega)
  have p:=(B.part_mem _ _ _).mp hk
  norm_num at h
  obtain ⟨A,u,l,jj,w⟩:=tune_mod z o (by decide) k 4 (by unfold Int.ModEq;omega)
  have x:A.At k 0 4 ∨ A.At k 2 8:=by
    rcases (by omega:B.x k%4=0 ∨ B.x k%4=2) with e|e <;> rw [e] at w
    · exact .inl w
    exact .inr w
  have g:Uniform A i j k:=⟨by unfold size;rw [u.band];exact m,l,jj,x⟩
  by_cases y:8≤(B.part 0 0).card
  · exact g.full (by rwa [u.part]) (by rwa [u.zone])
  exact g.short (by rw [u.part];omega) (by rw [u.part];omega)

#print axioms Board.mode
end

end Torus.Chain
