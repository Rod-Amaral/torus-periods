import TorusFiveFifth

/-! A common fourth digit and fixed fifth digits leave only the terminal slopes. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

theorem late_stack (ht : Valid T) {S : Finset K}
    (fixed : ∀ i ∈ S, G.Uniform c i b)
    (size : ∀ i ∈ S, 0 < G.mass c i)
    (num : ∀ i ∈ S, 6 ≤ G.mass c i+(G.slants c).card) :
    ∃ R : Stack T, ∀ i ∈ S, R.row i = G.batch c i := by
  have pick (i : K) : ∃ z, i ∈ S → G.Fifth c b i z := by
    by_cases h : i ∈ S
    · obtain ⟨z,hz⟩ := G.fifth_at ht (fixed i h) (size i h) (num i h)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hi => (h hi).elim⟩
  choose C hc using pick
  let R (i : K) := if i ∈ S then G.batch c i else ∅
  have member {i : K} {y : I} (hy : y ∈ R i) :
      i ∈ S ∧ ∃ k, G.val i k=c ∧ G.idx i k=y := by
    unfold R at hy
    split at hy
    · rename_i h
      obtain ⟨k,hk,e⟩ := mem_image.mp hy
      exact ⟨h,k,(mem_filter.mp hk).2,e⟩
    exact (notMem_empty _ hy).elim
  have incl (i : K) : R i ⊆ (G.late c b).pts := by
    intro y hy
    obtain ⟨_,k,hk,rfl⟩ := member hy
    exact mem_filter.mpr ⟨mem_univ _,⟨_,G.at_late hk⟩⟩
  have loc (i : K) (y : I) (hy : y ∈ R i) :
      ∃ k : ℤ, (y.val:ℤ)=G.t+5*(rep i+5*k) := by
    obtain ⟨_,k,_,rfl⟩ := member hy
    exact ⟨_,G.loc i k⟩
  have code (i : K) (y : I) (hy : y ∈ R i) :
      ∃ w : ℤ, (G.late c b).Z y=5*rep (C i)+25*w := by
    obtain ⟨hi,k,hk,rfl⟩ := member hy
    have e := Torus.Five.digits (hc i hi k hk)
    change ∃ w : ℤ, (((T (G.idx i k)).val:ℤ)-(G.a+25*rep c))/125-rep b=5*rep (C i)+25*w
    rw [G.at_late hk,Int.mul_ediv_cancel_left _ (by decide : (125:ℤ) ≠ 0),
      G.suffix2 (fixed i hi) hk]
    exact ⟨dropDigit (G.nextTail c b i k) (C i),by linear_combination 5*e⟩
  refine ⟨⟨G.late c b,rfl,G.t,R,C,incl,loc,code⟩,?_⟩
  intro i hi
  exact ite_eq_left hi

theorem limit_slants (ht : Valid T) (w : ∀ i, ∃ l, G.val i l ≠ c)
    (size : ∀ i, 3 ≤ G.mass c i) :
    ∃ i, G.mass c i+(G.slants c).card ≤ 5 := by
  by_contra! h
  have ne : 0 < (G.slants c).card := by
    obtain ⟨l,hl⟩ := w 0
    have sub : fiber (G.val 0) c ⊂ (univ : Finset K) :=
      ⟨subset_univ _,fun e => hl (mem_filter.mp (e (mem_univ l))).2⟩
    have small : G.mass c 0 < 5 := by simpa [ZMod.card,mass] using card_lt_card sub
    have := h 0
    omega
  obtain ⟨b,hb⟩ := G.same_fourth ht (S:=univ) w (fun i _ => size i)
    (by rw [card_univ,ZMod.card];omega) univ_nonempty
  obtain ⟨R,hr⟩ := G.late_stack ht hb (fun i _ => by have := size i;omega) (fun i _ => h i)
  apply R.impossible ht
  intro i
  rw [hr i (mem_univ _),G.batch_card]
  exact size i

#print axioms late_stack
#print axioms limit_slants
end Torus.Five.Profile.Band
