import TorusFiveRegionComplete

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p}

theorem MaximalCluster.no_change (d : MaximalCluster B z b F l) (odd : 2<p)
    (q : Change B z b l k R S v w) : False := by
  obtain ⟨r,hr⟩ := card_pos.mp (lt_trans (by decide) q.right.many)
  cases l with
  | zero =>
    obtain ⟨i,_,_,_,out,_⟩ := q.hit d.toCluster odd hr (c:=b) (by rfl)
    apply out
    rw [Agree,pow_zero];exact Int.modEq_one
  | succ l =>
    apply Nat.not_succ_le_self l
    apply d.minimal
    refine ⟨d.toColumn,(Nat.le_succ l).trans d.le,?_⟩
    intro c bc
    by_cases h : Agree (l+1) b c
    · exact d.all c h
    obtain ⟨G,g,_⟩ := q.complete d.toCluster odd hr bc h
    refine ⟨G,g,d.toTrack.interp g.toTrack odd q.right.many ?_⟩
    intro t ht
    obtain ⟨E,e,eq⟩ := q.complete d.toCluster odd ht bc h
    rw [e.unique g odd (by rfl)] at eq
    exact eq

def DigitGroup (y : ZMod p → ℤ) (k : ℕ) (u : ℤ) (S : Finset (ZMod p)) :=
  ∀ r∈S, Agree k u (y r)

omit [Fact p.Prime] in
theorem keep_digit {y : ZMod p → ℤ} (size : 4*p+12<5*R.card) (same : DigitGroup y k u R)
    (no : ∀ (v w : ℤ) (S T : Finset (ZMod p)), S ⊆ R → T ⊆ R →
      2<S.card → 2<T.card → 2*p+6<5*S.card →
      DigitGroup y (k+1) v S → DigitGroup y (k+1) w T →
      Agree k v w → ¬Agree (k+1) v w → False) :
    ∃ v : ℤ, ∃ V ⊆ R, R.card≤V.card+2 ∧ 4*p+12<10*V.card ∧ DigitGroup y (k+1) v V := by
  let S := R.filter fun r => Agree (k+1) u (y r)
  let T := R.filter fun r => ¬Agree (k+1) u (y r)
  have card : S.card+T.card=R.card := card_filter_add_card_filter_not ..
  have left : DigitGroup y (k+1) u S := fun _ h => (mem_filter.mp h).2
  have right : DigitGroup y (k+1) (u+2^k) T := by
    intro r hr
    obtain ⟨hr,n⟩ := mem_filter.mp hr
    exact (flip (same r hr) n).symm
  have lo : Agree k u (u+2^k) := by rw [Agree,Int.modEq_iff_dvd,add_sub_cancel_left]
  have hi : ¬Agree (k+1) u (u+2^k) := by
    rw [Agree,Int.modEq_iff_dvd,add_sub_cancel_left,pow_succ]
    intro d
    have e := Int.le_of_dvd (show 0<(2:ℤ)^k by positivity) d
    have : 0<(2:ℤ)^k := by positivity
    omega
  by_cases le : T.card≤S.card
  · have t : T.card≤2 := by
      by_contra! h
      exact no _ _ S T (filter_subset _ _) (filter_subset _ _) (by omega) h (by omega) left right lo hi
    exact ⟨_,S,filter_subset _ _,by omega,by omega,left⟩
  have t : S.card≤2 := by
    by_contra! h
    exact no _ _ T S (filter_subset _ _) (filter_subset _ _) (by omega) h (by omega)
      right left lo.symm (fun e => hi e.symm)
  exact ⟨_,T,filter_subset _ _,by omega,by omega,right⟩

#print axioms MaximalCluster.no_change
#print axioms keep_digit
end Torus.Paired
