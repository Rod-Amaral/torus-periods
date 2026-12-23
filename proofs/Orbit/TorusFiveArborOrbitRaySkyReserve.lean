import TorusFiveArborOrbitRaySkyPlan
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

variable {α:Type} [Fintype α] {G:Net α} {H M T J:Finset α} {m:ℕ}
theorem reserve_more (D:Bound G univ n) (B:H.card≤n) (A:Alone G H)
    (R:T.card≤2*n^3) (Y:∀v∉T,Alone G (near G univ v))
    (C:J.card≤n^2) (L:load n m+n^2*(n+1)<Fintype.card α):
    ∃M:Finset α,M.card=m ∧ Guarded G H M ∧ Disjoint J (zone G M):=by
  induction m with
  | zero=>
    exact ⟨∅,card_empty,⟨by simp,by simp [Alone],by simpa [fan] using A⟩,by simp [zone,fan]⟩
  | succ m ih=>
    obtain ⟨M,I,F₀,DJ⟩:=ih ((Nat.add_le_add_right (load_mono n (Nat.le_succ m)) _).trans_lt L)
    let W:=H ∪ fan G M
    have X:W.card≤n+m*n:=by
      rw [←I]
      exact (card_union_le _ _).trans (Nat.add_le_add B (fan_size D M))
    let U:=T ∪ M ∪ zone G (zone G W)
    have Q:U.card≤load n m:=by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add
      · exact (card_union_le _ _).trans (Nat.add_le_add R I.le)
      exact (zone_size D _).trans
        (Nat.mul_le_mul_right _ ((zone_size D _).trans (Nat.mul_le_mul_right _ X)))
    let P:=U ∪ zone G J
    have B':P.card≤load n m+n^2*(n+1):=(card_union_le _ _).trans
      (Nat.add_le_add Q ((zone_size D J).trans (Nat.mul_le_mul_right _ C)))
    have V:∃v,v∉P:=by
      by_contra! h
      rw [eq_univ_of_forall h,card_univ] at B'
      exact L.not_ge (B'.trans (Nat.add_le_add_right (load_mono n (Nat.le_succ m)) _))
    obtain ⟨v,R'⟩:=V
    have W':v∉U:=fun E=>R' (mem_union_left _ E)
    have J':v∉zone G J:=fun E=>R' (mem_union_right _ E)
    have U:v∉T:=fun E=>W' (mem_union_left _ (mem_union_left _ E))
    have Z:v∉M:=fun E=>W' (mem_union_left _ (mem_union_right _ E))
    refine ⟨insert v M,by rw [card_insert_of_notMem Z,I],
      F₀.more (Y v U) (fun E=>W' (mem_union_right _ E)),?_⟩
    apply disjoint_left.mpr
    intro x X K
    have H:=disjoint_left.mp DJ X
    rcases zone_mem.mp K with E|E
    · rcases mem_insert.mp E with rfl|E
      · exact J' (home _ X)
      exact H (home _ E)
    obtain ⟨y,Y',B₀⟩:=fan_member.mp E
    rcases mem_insert.mp Y' with rfl|Y'
    · exact J' (link_zone X (G.sym B₀))
    exact H (link_zone Y' B₀)


end
end Torus.Duplex.Sky
