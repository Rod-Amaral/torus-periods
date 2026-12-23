import TorusFiveArborOrbitRayDuskWall
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

variable [Fintype α] {G:Net α} {H M T:Finset α} {m:ℕ}

def load (n m:ℕ):ℕ:=2*n^3+m+(n+m*n)*(n+1)*(n+1)

theorem load_mono (n:ℕ) (H:k≤m):load n k≤load n m:=by
  unfold load
  exact Nat.add_le_add (Nat.add_le_add_left H _)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.mul_le_mul_right n H) _)))

theorem reserve (D:Bound G univ n) (B:H.card≤n) (A:Alone G H)
    (R:T.card≤2*n^3) (Y:∀v∉T,Alone G (near G univ v))
    (L:load n m<Fintype.card α):∃M:Finset α,M.card=m ∧ Guarded G H M:=by
  induction m with
  | zero=>
    refine ⟨∅,card_empty,by simp,by simp [Alone],?_⟩
    simpa [fan] using A
  | succ m ih=>
    obtain ⟨M,C,F⟩:=ih ((load_mono n (Nat.le_succ m)).trans_lt L)
    let W:=H ∪ fan G M
    have X:W.card≤n+m*n:=by
      rw [←C]
      exact (card_union_le _ _).trans (Nat.add_le_add B (fan_size D M))
    let P:=T ∪ M ∪ zone G (zone G W)
    have Q:P.card≤load n m:=by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add
      · exact (card_union_le _ _).trans (Nat.add_le_add R C.le)
      exact (zone_size D _).trans
        (Nat.mul_le_mul_right _ ((zone_size D _).trans (Nat.mul_le_mul_right _ X)))
    have V:∃v,v∉P:=by
      by_contra! h
      rw [eq_univ_of_forall h,card_univ] at Q
      exact L.not_ge (Q.trans (load_mono n (Nat.le_succ m)))
    obtain ⟨v,W'⟩:=V
    have U:v∉T:=fun E=>W' (mem_union_left _ (mem_union_left _ E))
    have Z:v∉M:=fun E=>W' (mem_union_left _ (mem_union_right _ E))
    exact ⟨insert v M,by rw [card_insert_of_notMem Z,C],
      F.more (Y v U) (fun E=>W' (mem_union_right _ E))⟩

theorem Guarded.avoid (C:Guarded G H M) (X:x∈M):x∉H ∪ fan G M:=by
  intro T
  rcases mem_union.mp T with L|L
  · exact disjoint_left.mp C.separate L X
  obtain ⟨y,Y,E⟩:=fan_member.mp L
  exact C.leaves _ Y _ X E

end
end Torus.Duplex.Dusk
