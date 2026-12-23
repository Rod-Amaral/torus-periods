import TorusFiveEightRectBudget

/-! A parity class of size six or seven would overload a direction through one of its points. -/
namespace Torus.Rectangle8
open Finset
variable (B : Board)

abbrev Board.cell (i j : I) := B.p j=B.p i ∧ B.q j=B.q i

theorem Board.level {i j k : I} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (a : B.cell i j) (b : B.cell i k) (big : 5 ≤ (B.out (B.p i)).card) :
    4*B.y j = 4*B.y i := by
  by_contra ne
  have twoL {v w : I} (h : B.cell v w) (z : 4*B.y w ≠ 4*B.y v) :
      2 ≤ (long (B.d v w)).card :=
    next _ (by rw [Board.d,map_sub,sub_eq_zero];exact h.1)
      (by rw [Board.d,map_sub,sub_eq_zero];exact h.2) (by rwa [Board.d,mul_sub,sub_ne_zero])
  have c := twoL a ne
  have w := B.two ij ik jk a.1 b.1
  by_cases e : 4*B.y k = 4*B.y i
  · have d : B.cell j k := ⟨b.1.trans a.1.symm,b.2.trans a.2.symm⟩
    have r := twoL d (e.trans_ne (Ne.symm ne))
    have u := twoL (v:=j) (w:=i) ⟨a.1.symm,a.2.symm⟩ (Ne.symm ne)
    have g := B.two ij.symm jk ik a.1.symm d.1
    rw [a.1] at g
    omega
  have := twoL b e
  omega

theorem Board.distinct {i j k : I} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (a : B.cell i j) (b : B.cell i k) (lo : 6 ≤ (B.row (B.p i)).card)
    (big : 5 ≤ (B.out (B.p i)).card) : 2*(B.x j-B.x i) ≠ 0 := by
  intro bad
  have cost {v : I} (iv : i ≠ v) (e : B.p v=B.p i) :
      1 ≤ (short (B.d i v)).card ∧ (B.q v=B.q i → 2 ≤ (short (B.d i v)).card) ∧
      (2*(B.x v-B.x i)=0 → 4 ≤ (short (B.d i v)).card) := by
    have w := B.one iv e
    have g := range (B.d i v) (by rw [Board.d,map_sub,sub_eq_zero];exact e)
      (by omega) (by
        rw [Board.d,map_sub,sub_eq_zero,mul_sub,sub_eq_zero]
        intro h
        by_cases he : v=j
        · subst v;exact B.level ij ik jk a b big
        exact B.level iv ij he ⟨e,h⟩ a big)
    exact ⟨g.1,fun h => g.2.1 (by rw [Board.d,map_sub,sub_eq_zero];exact h),g.2.2⟩
  let T := (B.row (B.p i)).erase i
  have jt : j ∈ T := by simp [T,ij.symm,a.1]
  have kt : k ∈ T.erase j := by simp [T,ik.symm,jk.symm,b.1]
  have bud := B.budget short B.cleanS i T (notMem_erase i _)
  rw [← add_sum_erase T _ jt,← add_sum_erase (T.erase j) _ kt] at bud
  have rem : ((T.erase j).erase k).card ≤
      ∑ v ∈ (T.erase j).erase k, (short (B.d i v)).card := by
    generalize hg : (T.erase j).erase k = S
    rw [show S.card = ∑ _ ∈ S, (1:ℕ) by simp]
    apply sum_le_sum
    intro v hv
    rw [← hg] at hv
    obtain ⟨vi,ve⟩ := mem_erase.mp (mem_erase.mp (mem_erase.mp hv).2).2
    exact (cost vi.symm ((B.inR _ _).mp ve)).1
  rw [card_erase_of_mem kt,card_erase_of_mem jt,show T.card = (B.row (B.p i)).card - 1
    from card_erase_of_mem (by simp)] at rem
  have c := (cost ij a.1).2.2 bad
  have d := (cost ik b.1).2.1 b.2
  omega

theorem triple {S : Finset I} (h : 3 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp
    (show 1 < (S.erase i).card by rw [card_erase_of_mem hi];omega)
  exact ⟨i,hi,j,(mem_erase.mp hj).2,k,(mem_erase.mp hk).2,(mem_erase.mp hj).1.symm,
    (mem_erase.mp hk).1.symm,jk⟩

theorem Board.no_middle (p : P) (lo : 6 ≤ (B.row p).card) : (B.out p).card < 5 := by
  by_contra! big
  let S (q : P) := (B.row p).filter (fun i => B.q i=q)
  have ex : ∃ q, 3 ≤ (S q).card := by
    by_contra! ng
    have tot : (B.row p).card = ∑ q, (S q).card :=
      card_eq_sum_card_fiberwise (f:=B.q) (fun _ _ => mem_univ _)
    have small := sum_le_sum (s:=univ) (fun q _ => Nat.le_of_lt_succ (ng q))
    rw [← tot,sum_const,card_univ,show Fintype.card P=2 from ZMod.card _,smul_eq_mul] at small
    omega
  obtain ⟨q,hq⟩ := ex
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := triple hq
  have sm {u v : I} (hu : u ∈ S q) (hv : v ∈ S q) : B.cell u v := by
    simp only [S,mem_filter,Board.inR] at hu hv
    exact ⟨hv.1.trans hu.1.symm,hv.2.trans hu.2.symm⟩
  have pi := (B.inR i p).mp (mem_filter.mp hi).1
  have pj := (B.inR j p).mp (mem_filter.mp hj).1
  have a := B.distinct ij ik jk (sm hi hj) (sm hi hk) (by rwa [pi]) (by rwa [pi])
  have b := B.distinct ik ij jk.symm (sm hi hk) (sm hi hj) (by rwa [pi]) (by rwa [pi])
  have c := B.distinct jk ij.symm ik.symm (sm hj hk) (sm hj hi) (by rwa [pj]) (by rwa [pj])
  have t := horiz (B.x j-B.x i) (B.x k-B.x i)
    (by rw [map_sub,sub_eq_zero];exact (sm hi hj).2) (by rw [map_sub,sub_eq_zero];exact (sm hi hk).2)
  rw [sub_sub_sub_cancel_right] at t
  exact t.elim a (fun x => x.elim b c)

#print axioms Board.no_middle
end Torus.Rectangle8
