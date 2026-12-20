import TorusFiveNarrow

/-! No cell of size three can be surrounded by only two inclinations
    if no row is constant at the chosen value. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K → K} {b c s t : K}

def Seen (f : K → K → K) (b c s : K) :=
  s ≠ 0 ∧ ∃ i, i ≠ b ∧ ∃ k, f i k = c+s*(i-b)

noncomputable def directions (f : K → K → K) (b c : K) : Finset K := by
  classical
  exact univ.filter (Seen f b c)

theorem member {r : K} : r ∈ directions f b c ↔ Seen f b c r := by
  classical
  simp [directions]

theorem more (w : ∀ i, ∃ k, f i k ≠ c) (i : K) (ib : i ≠ b) :
    ∃ r ∈ directions f b c, ∃ k, f i k=c+r*(i-b) := by
  obtain ⟨k,e⟩ := w i
  let r := (f i k-c)/(i-b)
  have rn := div_ne_zero (sub_ne_zero.mpr e) (sub_ne_zero.mpr ib)
  have q : f i k=c+r*(i-b) := by unfold r;rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ib)];ring
  exact ⟨r,member.mpr ⟨rn,i,ib,k,q⟩,k,q⟩

theorem lt_five (w : ∀ i, ∃ k, f i k ≠ c) (i : K) : (fiber (f i) c).card < 5 := by
  obtain ⟨k,ne⟩ := w i
  have sub : fiber (f i) c ⊆ rest k := by
    intro x hx
    rw [mem_rest]
    rintro rfl
    exact ne (mem_filter.mp hx).2
  exact lt_of_le_of_lt (card_le_card sub) (by
    rw [rest,card_erase_of_mem (mem_univ _),card_univ,ZMod.card];decide)

theorem fix_three {r : V} (hr : r ∈ opts) (ha : r.get 0 = 3)
    (hb : 0 < r.get 1) : r = one 3 := by
  have t : opts.all (fun v => decide (v.get 0 = 3 → 0 < v.get 1 → v=one 3)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t _ hr) ha hb

theorem no_two (cle : ∀ i, Clean (f i))
    (ok : ∀ s, s ≠ 0 → ∀ t, Rules (Counts f s t)) (w : ∀ i, ∃ k, f i k ≠ c)
    (mass : (fiber (f b) c).card = 3) (sn : s ≠ 0) (tn : t ≠ 0)
    (only : ∀ r ∈ directions f b c, r=s ∨ r=t) : False := by
  obtain ⟨k,hk⟩ := w b
  let A := f b k-c
  have an : A ≠ 0 := sub_ne_zero.mpr hk
  let D := A/s
  have dn : D ≠ 0 := div_ne_zero an sn
  have scale : s*D=A := mul_div_cancel₀ _ sn
  let v := t/s
  have vn : v ≠ 0 := div_ne_zero tn sn
  let g := pattern f b c A D
  have opt (i) : g i ∈ opts := in_list (clean (cle _) c an)
  have base : g 0=one 3 := by
    apply fix_three (opt 0)
    · simpa only [g,read f an,mul_zero,add_zero] using mass
    unfold g
    rw [read f an,mul_one,mul_zero,add_zero]
    exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,by unfold A;ring⟩⟩
  apply span (valid an dn b c ok) base vn
  intro i ni
  refine List.mem_filter.mpr ⟨opt i,Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,?_⟩⟩
  · change (pattern f b c A D i).get 0 < 5
    rw [read f an,mul_zero,add_zero]
    exact lt_five w _
  apply List.all_eq_true.mpr
  intro y _
  simp only [Bool.or_eq_true,beq_iff_eq]
  by_cases z : y=0
  · exact Or.inl (Or.inl (Or.inl z))
  by_cases none : (g i).get y = 0
  · exact Or.inr none
  let j := b+D*i
  have ne : j ≠ b := by unfold j;simpa using mul_ne_zero dn ni
  have p : 0 < (fiber (f j) (c+A*y)).card := by
    rw [← read f an]
    exact Nat.pos_of_ne_zero none
  obtain ⟨l,hl⟩ := card_pos.mp p
  let r := s*y/i
  have rn : r ≠ 0 := div_ne_zero (mul_ne_zero sn z) ni
  have eq : r*i = s*y := div_mul_cancel₀ _ ni
  have link : r*(j-b)=A*y := by
    unfold j
    rw [add_sub_cancel_left,← scale]
    linear_combination D*eq
  have hit : r ∈ directions f b c :=
    member.mpr ⟨rn,j,ne,l,by rw [link];exact (mem_filter.mp hl).2⟩
  rcases only r hit with u|u
  · rw [u] at eq
    exact Or.inl (Or.inl (Or.inr (mul_left_cancel₀ sn eq.symm)))
  rw [u] at eq
  left;right
  apply mul_left_cancel₀ sn
  rw [← eq,← mul_assoc,show s*v=t from mul_div_cancel₀ _ sn]

#print axioms no_two
end Torus.Five.Profile.Test
