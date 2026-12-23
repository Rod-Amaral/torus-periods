import TorusFiveBridgeOutside
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

noncomputable def pile (f : I→Point) (u:Q) :=
  (slice f (0:Q) 0).filter fun i => low q (f i)=u

variable (h : Board q p f)
include h

theorem Board.heavy (big : 4*q≤p) : ∃ u:Q, 4<(pile f u).card := by
  by_contra! e
  have sm := sum_le_sum (s:=univ) (fun u _ => e u)
  unfold pile at sm
  rw [sum_card_fiberwise_eq_card_filter _ univ (fun i => low q (f i)),
    filter_true_of_mem (fun i _ => mem_univ _),(h.spectrum 0 0).1,
    sum_const,card_univ,ZMod.card,smul_eq_mul] at sm
  omega

theorem Board.concentrate {u:Q} (thick : 4<(pile f u).card) {j:I}
    (out : xy p (f j)∉oval p f (0:Q) 0) : low q (f j)=u := by
  by_contra ne
  let t := col q (f j)/(low q (f j)-u)
  have e : t*(low q (f j)-u)=col q (f j) := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have inc : pile f u ⊆ common p f t (shear t (f j)) := by
    intro i hi
    obtain ⟨v,d⟩ := mem_filter.mp hi
    have m : col q (f i)=0 := by simpa [shear] using (mem_filter.mp v).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by
      unfold shear;rw [d,m];linear_combination e⟩,mem_image_of_mem _ v⟩
  exact Nat.not_lt_of_ge ((card_le_card inc).trans (h.cross t _ rfl out)) thick

theorem Board.light (cost : Test q p) (u:Q) : (pile f u).card≤4 := by
  by_contra! thick
  obtain ⟨j,out⟩ := h.outside
  have v := h.concentrate thick out
  let V := univ.filter (fun i => low q (f i)=u)
  let W := univ.filter (fun i => low q (f i)≠u)
  let T (t:Q) := common p f t (shear t (f j))
  have sub : W ⊆ univ.biUnion T := by
    intro i hi
    have d := (mem_filter.mp hi).2
    obtain ⟨t,ht⟩ := slope (i:=i) (j:=j) (f:=f) (by rwa [v])
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,
      Classical.byContradiction fun k => d (h.concentrate thick k)⟩⟩
  have sz : W.card≤4*q := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    have b : ∑ t, (T t).card ≤ ∑ _t:Q, 4 := sum_le_sum fun t _ => h.cross t _ rfl out
    simpa [ZMod.card,mul_comm] using b
  have sum : V.card+W.card=q*(p+1) :=
    (card_filter_add_card_filter_not (s:=univ) (fun i => low q (f i)=u)).trans
      (card_univ.trans h.size)
  exact h.not_dense cost (V:=V) (u:=u) (fun _ a => (mem_filter.mp a).2) (by omega)

#print axioms Board.light
end Torus.Bridge
