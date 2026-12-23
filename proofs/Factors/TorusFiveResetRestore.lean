import TorusFiveResetReflect

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p} {d m : ℕ}

theorem MaximalCluster.restore (d : MaximalCluster B z b F (l+1)) (stage : Stage B z k)
    (odd : 2<p) (hi : k≤a) (em : m≤l+k) (many : 2<R.card)
    (sel : DigitGroup (B.y ∘ F) (m+1) u R) :
    ∃ V : Finset (ZMod p), p≤V.card+2 ∧ DigitGroup (B.y ∘ F) (m+1) u V := by
  let V := univ.filter fun r => Agree (m+1) u (B.y (F r))
  let T := univ.filter fun r => ¬Agree (m+1) u (B.y (F r))
  have card : V.card+T.card=p := by
    unfold V T
    rw [card_filter_add_card_filter_not,card_univ,ZMod.card]
  have small : T.card≤2 := by
    by_contra! large
    apply Nat.not_succ_le_self l
    apply d.minimal
    refine ⟨d.toColumn,(Nat.le_succ l).trans d.le,?_⟩
    intro c bc
    by_cases h : Agree (l+1) b c
    · exact d.all c h
    obtain ⟨r,hr⟩ := card_pos.mp (lt_trans (by decide) large)
    obtain ⟨G,g,_⟩ := d.reflect stage odd hi bc h em many sel (t:=r) (mem_filter.mp hr).2
    refine ⟨G,g,d.toTrack.interp g.toTrack odd large ?_⟩
    intro t ht
    obtain ⟨E,e,eq⟩ := d.reflect stage odd hi bc h em many sel (t:=t) (mem_filter.mp ht).2
    rw [e.unique g odd (by rfl)] at eq
    exact eq
  exact ⟨V,by omega,fun _ e => (mem_filter.mp e).2⟩

theorem MaximalCluster.reset (d : MaximalCluster B z b F l) (stage : Stage B z k)
    (large : 7≤p) (hi : k≤a) :
    ∃ u : ℤ, ∃ V : Finset (ZMod p), p≤V.card+2 ∧ DigitGroup (B.y ∘ F) (l+k) u V := by
  have odd : 2<p := by omega
  suffices claim : ∀ j≤l, ∃ u : ℤ, ∃ V : Finset (ZMod p), p≤V.card+2 ∧
      DigitGroup (B.y ∘ F) (j+k) u V from claim l le_rfl
  intro j hj
  induction j with
  | zero =>
    rw [zero_add]
    exact ⟨B.y (F 0),univ,by simp [ZMod.card],fun r _ => stage.common odd hi d.toColumn _ _⟩
  | succ j ih =>
    obtain ⟨u,U,size,sel⟩ := ih (by omega)
    let L := U.filter fun i => Agree (j+k+1) u (B.y (F i))
    let T := U.filter fun i => ¬Agree (j+k+1) u (B.y (F i))
    have card : L.card+T.card=U.card := card_filter_add_card_filter_not ..
    have pick : ∃ v : ℤ, ∃ S : Finset (ZMod p), 2<S.card ∧ DigitGroup (B.y ∘ F) (j+k+1) v S := by
      by_cases good : 2<L.card
      · exact ⟨u,L,good,fun _ h => (mem_filter.mp h).2⟩
      exact ⟨u+2^(j+k),T,by omega,fun r h =>
        (flip (sel r (mem_filter.mp h).1) (mem_filter.mp h).2).symm⟩
    obtain ⟨v,S,many,e⟩ := pick
    rw [show j+1+k=j+k+1 by omega]
    cases l with
    | zero => omega
    | succ l =>
      exact ⟨v,d.restore stage odd hi (by omega) many e⟩

#print axioms MaximalCluster.reset
end Torus.Paired
