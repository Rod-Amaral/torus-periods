import TorusFiveGainRelease
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ} {f:ℕ→ZMod p} {A B C i j l r:ZMod p}

def groupSize (p a:ℕ) (f:ℕ→ZMod p) (A:ZMod p) :=
  ((range (p^a)).filter fun x => f x=A).card

def Majority (p a:ℕ) (f:ℕ→ZMod p) (A:ZMod p) := p^a<2*groupSize p a f A
def Present (p a:ℕ) (f:ℕ→ZMod p) (A:ZMod p) := ∃ x<p^a, f x=A
def Solid (p a:ℕ) (f:ℕ→ZMod p) (A:ZMod p) := ∀ x<p^a, f x=A

omit [Fact p.Prime] in
theorem Majority.present (g:Majority p a f A) : Present p a f A := by
  unfold Majority groupSize at g
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<((range (p^a)).filter fun x => f x=A).card by omega)
  exact ⟨x,mem_range.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

theorem Solid.many (g:Solid p a f A) : Majority p a f A := by
  unfold Majority groupSize
  rw [filter_true_of_mem (fun x hx => g x (mem_range.mp hx)),card_range]
  have := Nat.pow_pos (prime p).pos (n:=a)
  omega

omit [Fact p.Prime] in
theorem Majority.unique (g:Majority p a f A) (w:Majority p a f B) : A=B := by
  by_contra v
  let U (c:F) := (range (p^a)).filter fun x => f x=c
  have h : Disjoint (U A) (U B) := by
    exact disjoint_left.mpr fun _ x y => v ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
  have t := card_le_card (union_subset (filter_subset (fun x => f x=A) (range (p^a)))
    (filter_subset (fun x => f x=B) (range (p^a))))
  rw [card_union_of_disjoint h,card_range] at t
  change p^a<2*(U A).card at g
  change p^a<2*(U B).card at w
  change (U A).card+(U B).card≤p^a at t
  omega

theorem all_majority (g:∀ i:F, Majority p a (f ∘ put i) A) :
    Majority p (a+1) f A := by
  have e : groupSize p (a+1) f A=∑ i:F,groupSize p a (f ∘ put i) A := by
    unfold groupSize
    simp only [card_filter]
    rw [sum_digits];rfl
  unfold Majority
  rw [e,mul_sum]
  have u := sum_lt_sum_of_nonempty (s:=univ) (f:=fun _:F => p^a)
    (g:=fun i => 2*groupSize p a (f ∘ put i) A) univ_nonempty (fun i _ => g i)
  simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul,←pow_succ'] using u

theorem Beyond.blocked (ho:2<p) (g:¬Beyond p a f i A) :
    Majority p (a+1) f A := by
  unfold Beyond at g
  push Not at g
  apply lt_of_lt_of_le (other_fraction ho a i)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨h,n⟩ := mem_filter.mp hx
  obtain ⟨l,y,hy,rfl⟩ := breakdown (mem_range.mp h)
  rw [put_cast] at n
  exact mem_filter.mpr ⟨h,g l n y hy⟩

#print axioms all_majority
end Torus.Pencil
