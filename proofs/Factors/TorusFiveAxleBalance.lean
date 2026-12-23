import TorusFiveAxleSource
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

variable {R S:ZMod 2} (h:Origin a n z f A i l R S)
include h

theorem Origin.balance (hx:x<2^(a+2)) (hd:d≤2) :
    2^(a+1)*token d (z (put i (put R 0))-z (put l x))+
    2^(a+1)*token d (z (put i (put S 0))-z (put l x))+
    2*load (a+2) d bit (child z l) x = 2^(a+2) := by
  have g := h.full _ (put_lt l hx) (h.out _ hx) d hd
  have v (j:ZMod 2) (y:ℕ) (hy:y<2^(a+1)) :
      (2:ℤ)^(d+1)∣z (put i (put j y))-z (put i (put j 0)) :=
    (pow_dvd_pow _ (by omega:d+1≤3)).trans (h.steady j hy)
  rw [load_step h.ok.lip,cross_stable_pair h.li.symm v] at g
  rcases (by decide : ∀ R S:ZMod 2, S≠R → R=0 ∧ S=1 ∨ R=1 ∧ S=0) R S h.sr with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  rw [add_comm (_ * _) (_ * _)]
  exact g

theorem Origin.mid : UniformAt (a+1) 1 (2^a) (child z l) := by
  intro x hx
  change load (a+2) 1 bit (child z l) x = 2^a
  have g:=h.balance hx (by decide:1≤2)
  have no : ¬Exact 2 1 (z (put i (put S 0))-z (put l x)) := fun e => e.2 (h.close hx)
  rw [token,ite_eq_left (h.gap hx (by positivity)),token,ite_eq_right no,pow_succ' _ (a+1),pow_succ' _ a] at g
  omega

theorem Origin.second (hx:x<2^(a+2)) :
    load (a+2) 2 bit (child z l) x =
      2^a*(if (8:ℤ)∣z (put i (put S 0))-z (put l x) then 2 else 1) := by
  have g:=h.balance hx le_rfl
  have no : ¬Exact 2 2 (z (put i (put R 0))-z (put l x)) := fun e =>
    (h.gap hx (by positivity)).2 e.1
  rw [token,ite_eq_right no,token,
    pow_succ' (2:ℕ) (a+1),pow_succ' (2:ℕ) a] at g
  norm_num [Exact,h.close hx] at g
  split_ifs at * <;> omega

theorem Origin.eqcost (hx:x<2^(a+2)) (hy:y<2^(a+2)) :
    SameCost (a+1) (child z l) x y ↔ (4:ℤ)∣child z l y-child z l x := by
  have e := h.close hx
  have b := h.close hy
  have c := dy h.ok.lip l x y
  rw [SameCost,h.second hy,h.second hx,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,←mul_sub,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(2:ℤ)≠0))]
  split_ifs <;> omega

#print axioms Origin.mid
#print axioms Origin.eqcost
end Torus.Pencil
