import TorusFiveScaleBand
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
open scoped Classical

def agrees (k m:ℕ) : Prop :=
  heightIndex m ^ k < exponent m ^ (k+1) ∧ exponent m ^ k < heightIndex m ^ (k+1)

theorem compare {k:ℕ} (pk:0<k) (v:within D m)
    (lo:scaleTop ((130*D+391)^(k+1))≤m) : agrees k m := by
  let c := 130*D+391
  let t := heightIndex m
  let e := exponent m
  have large : c^(k+1)≤t := index_le lo
  have g : c≤t := (Nat.le_pow (Nat.succ_pos k)).trans large
  have a : t<c*e := v.1.trans_le (Nat.mul_le_mul_right _ (by unfold c;omega))
  have b : e<c*t := by
    have ub : e≤128*t+262 := v.2
    have l := Nat.mul_le_mul_right t (by unfold c;omega : 391≤c)
    unfold c at g
    omega
  have l : c^k<e := by
    apply (Nat.mul_lt_mul_left (by unfold c;omega : 0<c)).mp
    rw [←pow_succ']
    exact large.trans_lt a
  constructor
  · have u := Nat.pow_lt_pow_left a pk.ne'
    rw [mul_pow] at u
    rw [pow_succ']
    exact u.trans_le (Nat.mul_le_mul_right _ l.le)
  · have u := Nat.pow_lt_pow_left b pk.ne'
    rw [mul_pow] at u
    rw [pow_succ']
    exact u.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold c;omega : 0<c)
      (Nat.le_succ k) |>.trans large))

theorem normal {k:ℕ} (pk:0<k) (D:ℕ) :
    ∃ B:ℕ,∀ N:ℕ,B≤N →
    D*((upto N).filter (fun m => 1<m ∧ ¬agrees k m)).card ≤ N := by
  let d := 18*(D+1)
  let A := scaleTop ((130*d+391)^(k+1))
  refine ⟨scaleTop (130*d)+2*D*A,?_⟩
  intro N hn
  have v := band (by unfold d;omega : 1<d) (by omega : scaleTop (130*d)≤N)
  let T := (upto N).filter (fun m => 1<m ∧ ¬within d m)
  have sub : (upto N).filter (fun m => 1<m ∧ ¬agrees k m) ⊆ upto A ∪ T := by
    intro m hm
    obtain ⟨mem,h,e⟩ := mem_filter.mp hm
    by_cases sm:m≤A
    · exact mem_union_left _ (mem_upto.mpr ⟨by omega,sm⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,h,fun u => e (compare pk u (le_of_not_ge sm))⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [size_upto] at bound
  change d*T.card≤9*N at v
  have z := (Nat.mul_le_mul_right T.card (by unfold d;omega : 18*D≤d)).trans v
  rw [mul_assoc] at z
  have bb := Nat.mul_le_mul_left D bound
  rw [mul_add] at bb
  rw [mul_assoc 2] at hn
  omega

#print axioms normal
end Torus.Distribution
