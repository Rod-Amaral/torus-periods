import TorusFiveForestBase
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}

theorem most_child (a:ℕ) (f:ℕ→F) (A:F) :
    ∃ i:F, groupSize p (a+1) f A≤p*groupSize p a (f ∘ put i) A := by
  obtain ⟨i,_,e⟩ := exists_max_image (univ:Finset F)
    (fun l => groupSize p a (f ∘ put l) A) univ_nonempty
  have g := sum_le_card_nsmul univ (fun l => groupSize p a (f ∘ put l) A) _ e
  rw [card_univ,ZMod.card,smul_eq_mul] at g
  exact ⟨i,by rw [group_total];exact g⟩

theorem most_color (a:ℕ) (f:ℕ→F) : ∃ A:F,p^a≤groupSize p (a+1) f A := by
  have sum : (∑ A:F,groupSize p (a+1) f A)=p^(a+1) := by
    unfold groupSize
    simp only [card_filter]
    rw [sum_comm]
    simp
  by_contra! no
  have w := sum_lt_sum_of_nonempty (s:=univ) (f:=groupSize p (a+1) f)
    (g:=fun _:F => p^a) univ_nonempty (fun i _ => no i)
  rw [sum,sum_const,card_univ,ZMod.card,smul_eq_mul,pow_succ'] at w
  exact lt_irrefl _ w

omit [Fact p.Prime] in
theorem Moves.few (v:Moves p a f) (A:ZMod p) : groupSize p a f A<p^a := by
  obtain ⟨x,hx,y,hy,ne⟩ := v
  have bad : ∃ x∈range (p^a), f x≠A := by
    by_cases h:f x=A
    · exact ⟨_,mem_range.mpr hy,fun g => ne (h.trans g.symm)⟩
    exact ⟨_,mem_range.mpr hx,h⟩
  obtain ⟨i,hi,e⟩ := bad
  have g : ((range (p^a)).filter (fun x => f x=A)).card < (range (p^a)).card :=
    card_lt_card ⟨filter_subset _ _,fun sub => e (mem_filter.mp (sub hi)).2⟩
  rwa [card_range] at g

theorem other_copy (v:Moves p a (f ∘ put i)) (large:p^a≤groupSize p (a+1) f A) :
    ∃ l:F,l≠i ∧ Present p a (f ∘ put l) A := by
  by_contra! no
  rw [group_total,sum_eq_single_of_mem i (mem_univ _)] at large
  · exact (v.few A).not_ge large
  intro l _ li
  unfold groupSize
  rw [filter_eq_empty_iff.mpr (fun x hx e => no l li ⟨x,mem_range.mp hx,e⟩),card_empty]

theorem Linked.enter (u:Linked p (a+2) s z f A) (h:Feasible p (a+2) n z)
    (all:Crowded p a s (child z i)) (v:Moves p (a+1) (f ∘ put i))
    (large:p^(a+1)≤groupSize p (a+2) f A) :
    Linked p (a+1) s (child z i) (f ∘ put i) A := by
  obtain ⟨l,li,y,hy,eq⟩ := other_copy v large
  intro x hx w hw ex ew
  have g := all.extra h li hx hy (u _ (put_lt i hx) _ (put_lt l hy) ex eq)
  have f' := all.extra h li hw hy (u _ (put_lt i hw) _ (put_lt l hy) ew eq)
  have b := dvd_sub g f'
  rw [sub_sub_sub_cancel_left,dy h.lip,pow_succ'] at b
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr (prime p).ne_zero) b

#print axioms Linked.enter
end Torus.Pencil
