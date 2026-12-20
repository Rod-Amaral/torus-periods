import TorusFiveConstantRows

/-! Digit coordinates after proving that a valid table agrees modulo five. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

structure Board (T : Data) where
  a : K
  F : K → K → K
  Z : K → K → K → ℤ
  code : ∀ x i k, ((T (index x i k)).val:ℤ) = rep a + 5*(rep (F x i)+5*Z x i k)

namespace Board

theorem exists_board (ht : Valid T) : Nonempty (Board T) := by
  let a := ((T 0).val:K)
  let Y (x i k : K) := (((T (index x i k)).val:ℤ)-rep a)/5
  have E (x i k : K) : ((T (index x i k)).val:ℤ)=rep a+5*Y x i k := by
    have low := flat125 ht (index x i k) 0
    change ((T (index x i k)).val:ℤ) ≡ (T 0).val [ZMOD ((5:ℕ):ℤ)] at low
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast] at low
    have dv := five_dvd (((T (index x i k)).val:ℤ)-rep a) (by
      rw [Int.cast_sub,cast_rep,sub_eq_zero];exact low)
    unfold Y
    rw [Int.mul_ediv_cancel' dv]
    ring
  let F (x i : K) := (Y x i 0:K)
  have fixed (x i k : K) : (Y x i k:K)=F x i := by
    have q := ht.1 ⟨2,by decide⟩ (index x i 0) (index x i k)
      ⟨rep k-rep 0,by rw [digits,digits];norm_num;ring⟩
    rw [E,E] at q
    change (Y x i k:K)=(Y x i 0:K)
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
    obtain ⟨u,hu⟩ := q
    exact ⟨-u,by norm_num at hu ⊢;omega⟩
  refine ⟨a,F,(fun x i k => dropDigit (Y x i k) (F x i)),fun x i k => ?_⟩
  exact (E x i k).trans (congrArg (fun r : ℤ => rep a+5*r) (Torus.Five.digits (fixed x i k)))

variable (P : Board T)

def active (x : K) := ∃ i j, P.F x i ≠ P.F x j
def A (x i : K) : K := P.Z x i 0

def section0 (x : K) : Cluster T 0 0 where
  le := by decide
  x := x
  b := P.a
  rows := univ
  Z := fun i k => rep (P.F x i)+5*P.Z x i k
  code := by
    intro i _ k
    simp only [pow_zero,one_mul,zero_add,P.code]

def section1 (x b : K) : Cluster T 1 (rep P.a) where
  le := by decide
  x := x
  b := b
  rows := fiber (P.F x) b
  Z := P.Z x
  code := by
    intro i hi k
    rw [P.code,(mem_filter.mp hi).2,pow_one]

@[simp] theorem lowVal (x i k : K) : (P.section0 x).val i k=P.F x i := by
  simp [Cluster.val,section0,show (5:K) = 0 by decide]

theorem different {x : K} (act : P.active x) (c : K) : ∃ i, P.F x i ≠ c := by
  obtain ⟨i,j,h⟩ := act
  by_contra! e
  exact h ((e i).trans (e j).symm)

#print axioms exists_board
end Board
end Torus.Five.Profile
