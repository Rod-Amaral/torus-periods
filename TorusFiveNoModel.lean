import TorusFiveReindex

/-! Any orientations reduce to a class of size four or to a split pair. -/
namespace Torus.Five.Balanced
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def orient (x : K) := if x=1 ∨ x= -1 then (1:K) else 2

theorem flip (x : K) (nx : x ≠ 0) : orient (2*x) = 1 ↔ ¬ orient x = 1 := by
  revert x
  unfold orient
  decide +kernel

theorem normal (x y r : K) (nx : x ≠ 0) (ny : y ≠ 0) (h : Avoids r x y) :
    Avoids r (orient x) (orient y) := by
  revert x y r
  unfold Avoids orient
  decide +kernel

theorem scaled {x y r c : K} (nc : c ≠ 0) (h : Avoids r x y) :
    Avoids (c*r) (c*x) (c*y) := by
  obtain ⟨a,b,d,e⟩ := h
  refine ⟨fun f => mul_ne_zero nc a ?_,fun f => mul_ne_zero nc b ?_,
    fun f => mul_ne_zero nc d ?_,fun f => mul_ne_zero nc e ?_⟩ <;> linear_combination f

def ones (u : K → K) := univ.filter fun i => orient (u i) = 1

theorem minority (u : K → K) (nu : ∀ i, u i ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (ones (fun i => c*u i)).card ≤ 2 := by
  by_cases a : (ones u).card ≤ 2
  · exact ⟨1,one_ne_zero,by simpa using a⟩
  have E : ones (fun i => 2*u i) = (ones u)ᶜ := by
    ext x
    simp [ones,flip (u x) (nu x)]
  refine ⟨2,by decide,?_⟩
  rw [E,card_compl,ZMod.card]
  omega

theorem remap {a b : K} (nb : b ≠ 0) : Function.Injective (change a b) := by
  intro i j e
  exact mul_left_cancel₀ nb (add_left_cancel e)

namespace Model
variable (M : Model)

theorem sparse (u : K → K) (small : (ones u).card ≤ 2) (nz : M.L ≠ 0)
    (h : ∀ i j, i ≠ j → Avoids (M.R i j) (orient (u i)) (orient (u j))) : False := by
  have mem (i : K) : i ∈ ones u ↔ orient (u i) = 1 := by simp [ones]
  have no (i : K) (hi : i ∉ ones u) : orient (u i) = 2 := by
    have := mt (mem i).mpr hi
    unfold orient at this ⊢
    split
    · rename_i ht
      exact (this (ite_eq_left ht)).elim
    rfl
  by_cases two : (ones u).card = 2
  · obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp two
    let f := change a (b-a)
    have inj : Function.Injective f := remap (sub_ne_zero.mpr ab.symm)
    have fa : f 0 = a := by simp [f,change]
    have fb : f 1 = b := by simp [f,change]
    have label (i : K) : orient (u (f i)) = splitPair i := by
      have m : f i ∈ ones u ↔ i=0 ∨ i=1 := by
        rw [eq,mem_insert,mem_singleton,← fa,← fb,inj.eq_iff,inj.eq_iff]
      unfold splitPair
      split
      · exact (mem _).mp (m.mpr (by assumption))
      exact no _ (mt m.mp (by assumption))
    apply (M.perm a (b-a)).mixed
    intro i j ij
    rw [R_perm,← label i,← label j]
    exact h _ _ (inj.ne ij)
  obtain ⟨a,out⟩ : ∃ a : K, ∀ x ∈ ones u, x=a := by
    by_cases ne : (ones u).Nonempty
    · obtain ⟨a,ha⟩ := ne
      exact ⟨a,fun x hx => card_le_one.mp (by omega : (ones u).card ≤ 1) x hx a ha⟩
    exact ⟨0,fun _ hx => (ne ⟨_,hx⟩).elim⟩
  have lack (i : K) (hi : i ≠ 0) : orient (u (change a 1 i)) = 2 := by
    apply no
    intro hm
    exact hi (by simpa [change] using out _ hm)
  apply (M.perm a 1).large (by simp [perm,nz]) (u:=2) (by decide)
  intro i j ni nj ij
  have H := h _ _ ((remap (a:=a) one_ne_zero).ne ij)
  rw [lack i ni,lack j nj] at H
  rw [R_perm]
  exact H

theorem impossible (u : K → K) (nu : ∀ i, u i ≠ 0) (nz : M.L ≠ 0)
    (h : ∀ i j, i ≠ j → Avoids (M.R i j) (u i) (u j)) : False := by
  obtain ⟨c,nc,small⟩ := minority u nu
  apply (M.mul c).sparse _ small (mul_ne_zero nc nz)
  intro i j ij
  rw [R_mul]
  exact normal _ _ _ (mul_ne_zero nc (nu i)) (mul_ne_zero nc (nu j))
    (scaled nc (h i j ij))

#print axioms impossible
end Model
end Torus.Five.Balanced
