import TorusFiveTwoSlants

/-! Six constraints suffice for the three-block mass obstruction. -/
namespace Torus.Five.Profile.Mass
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {A B C : K → ℕ} {x y z : K}

def band (A : K → ℕ) (n : ℕ) := univ.filter (fun v => n ≤ A v)
def count (A : K → ℕ) (n : ℕ) := (band A n).card

theorem down (A : K → ℕ) (n : ℕ) : count A (n+1) ≤ count A n := by
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,le_trans (Nat.le_succ n) (mem_filter.mp hv).2⟩

theorem threshold_data (A : K → ℕ) (cap : ∀ i, A i ≤ 5) :
    count A 1 ≤ 5 ∧ count A 2 ≤ count A 1 ∧ count A 3 ≤ count A 2 ∧
    count A 4 ≤ count A 3 ∧ count A 5 ≤ count A 4 ∧
    (∑ i, A i) = count A 1+count A 2+count A 3+count A 4+count A 5 := by
  refine ⟨(card_le_card (subset_univ _)).trans (by rw [card_univ,ZMod.card]),
    down A 1,down A 2,down A 3,down A 4,?_⟩
  have E (i : K) : A i=(if 1 ≤ A i then 1 else 0)+(if 2 ≤ A i then 1 else 0)+
      (if 3 ≤ A i then 1 else 0)+(if 4 ≤ A i then 1 else 0)+(if 5 ≤ A i then 1 else 0) := by
    have := cap i
    split_ifs <;> omega
  rw [sum_congr rfl (fun i _ => E i)]
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,count,band]

def test3 (i j k : ℕ) := i=0 ∨ j=0 ∨ k=0 ∨ i+j+k ≤ 6

structure Packet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def fits (r : Packet) (a b c d : ℕ) :=
  decide (r.a ≤ a ∧ r.b ≤ b ∧ r.c ≤ c ∧ r.d ≤ d)

def list0 : List Packet := [⟨3,2,2,2⟩,
  ⟨3,3,3,1⟩,
  ⟨4,3,2,1⟩,
  ⟨4,4,1,1⟩,
  ⟨4,4,3,0⟩,
  ⟨5,2,2,1⟩,
  ⟨5,3,1,1⟩,
  ⟨5,3,3,0⟩,
  ⟨5,4,2,0⟩,
  ⟨5,5,1,0⟩]

def list1 : List Packet := [⟨2,2,2,1⟩,
  ⟨3,2,1,1⟩,
  ⟨3,3,2,0⟩,
  ⟨4,1,1,1⟩,
  ⟨4,2,2,0⟩,
  ⟨4,3,1,0⟩,
  ⟨4,4,0,0⟩,
  ⟨5,2,1,0⟩,
  ⟨5,3,0,0⟩]

def list2 : List Packet := [⟨2,2,2,0⟩,
  ⟨3,2,1,0⟩,
  ⟨4,1,1,0⟩,
  ⟨4,4,0,0⟩,
  ⟨5,3,0,0⟩]

set_option maxHeartbeats 2400000 in
theorem checked0 : ∀ a b c d : Fin 6, b.val ≤ a.val → c.val ≤ b.val → d.val ≤ c.val →
    11 ≤ a.val+b.val+c.val+2*d.val →
    list0.any (fun r => fits r a.val b.val c.val d.val) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem checked1 : ∀ a b c d : Fin 6, b.val ≤ a.val → c.val ≤ b.val → d.val ≤ c.val →
    8 ≤ a.val+b.val+c.val+2*d.val →
    list1.any (fun r => fits r a.val b.val c.val d.val) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem checked2 : ∀ a b c d : Fin 6, b.val ≤ a.val → c.val ≤ b.val → d.val ≤ c.val →
    8 ≤ a.val+b.val+c.val+2*c.val →
    list2.any (fun r => fits r a.val b.val c.val d.val) = true := by
  decide +kernel

def big (a b c : ℕ) := decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 7 ≤ a+b+c)
def clash (p q r : Packet) :=
  big p.a q.c r.c || big p.b q.b r.c || big p.b q.d r.a ||
  big p.c q.b r.b || big p.c q.c r.a || big p.d q.a r.b

set_option maxHeartbeats 800000 in
theorem checked : (list0.all fun p => list1.all fun q => list2.all fun r => clash p q r) = true := by
  decide +kernel

theorem picked (A : K → ℕ) (cap : ∀ i, A i ≤ 5) {n : ℕ} (ge : n ≤ ∑ i, A i)
    {t : ℕ}
    {l : List Packet}
    (verify : ∀ a b c d : Fin 6, b.val ≤ a.val → c.val ≤ b.val → d.val ≤ c.val →
      n ≤ a.val+b.val+c.val+2*(if t=3 then c.val else d.val) →
        l.any (fun r => fits r a.val b.val c.val d.val) = true) :
    ∃ r ∈ l, r.a ≤ count A 1 ∧ r.b ≤ count A 2 ∧ r.c ≤ count A 3 ∧ r.d ≤ count A 4 := by
  have H := threshold_data A cap
  have lt (i) : count A i < 6 := by
    have := card_le_card (subset_univ (band A i))
    rw [card_univ,ZMod.card] at this
    unfold count;omega
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (verify ⟨_,lt 1⟩ ⟨_,lt 2⟩ ⟨_,lt 3⟩ ⟨_,lt 4⟩
    H.2.1 H.2.2.1 H.2.2.2.1 (by dsimp only;split <;> omega))
  exact ⟨r,hr,of_decide_eq_true h⟩

#print axioms checked
end Torus.Five.Profile.Mass
