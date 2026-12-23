import TorusFiveNextFixed
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem only_pair (hz:Lip 3 z) (act:Active (root 3 z)) (li:l≠i) (eq:root 3 z l=root 3 z i)
    (hd:0<d) (x a:ℕ) (r:T) :
    cross a d r z i x = ∑t∈range (3^a),if matchAt 3 d 0 r ((put l t:ℤ)-put i x)
        (z (put l t)-z (put i x)) then 1 else 0 := by
  rw [cross,sum_eq_single_of_mem l (mem_univ _)]
  · simp [li]
  intro s _ sl
  apply sum_eq_zero
  intro y _
  apply ite_eq_right
  rintro ⟨si,w⟩
  have g:root 3 z s=root 3 z i:=by
    rw [←residue hz s y,←residue hz i x,ZMod.intCast_eq_intCast_iff]
    have v:=Int.modEq_iff_dvd.mp w
    have e:=(dvd_pow_self (3:ℤ) hd.ne').trans ((pow_dvd_pow _ (by omega:d≤0+1+d)).trans v)
    exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp ((dvd_sub_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _) _)).mp e))
  have C (k:T):root 3 z k=root 3 z i:=by
    have m:=mem_univ k
    rw [three s l i sl si li] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact g
    · exact eq
    rfl
  obtain ⟨a,b,c⟩:=act
  exact c ((C a).trans (C b).symm)

theorem hit_any {x y:ℕ} (v:(3:ℤ)^d∣z (put l y)-z (put i x)) (r:T) :
    matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) ↔
      (((z (put l y)-z (put i x))/(3:ℤ)^d:ℤ):T)=r*(l-i) := by
  rw [matchAt,Nat.cast_ofNat,show 0+1+d=d+1 by omega,pow_succ,mul_assoc]
  have E:=Int.mul_ediv_cancel' v
  conv_lhs => lhs;rw [←E]
  have m {A B:ℤ}:(3:ℤ)^d*A≡(3:ℤ)^d*B [ZMOD (3:ℤ)^d*3] ↔ A≡B [ZMOD 3] :=
    ⟨fun h=>Int.ModEq.mul_left_cancel' (by positivity:(3:ℤ)^d≠0) h,fun h=>h.mul_left'⟩
  rw [m,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val,Nat.cast_ofNat]

theorem only_sum (hz:Lip 3 z) (act:Active (root 3 z)) (li:l≠i) (eq:root 3 z l=root 3 z i)
    (x a:ℕ) :
    cross a 1 1 z i x + cross a 1 2 z i x≤3^a := by
  rw [only_pair hz act li eq (by decide),only_pair hz act li eq (by decide),←sum_add_distrib]
  have s:∑_∈range (3^a),(1:ℕ)=3^a:=by simp
  refine le_trans ?_ s.le
  apply sum_le_sum
  intro t _
  have g:(3:ℤ)^1∣z (put l t)-z (put i x):=by
    rw [pow_one,←Int.modEq_iff_dvd,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,residue hz,residue hz,eq]
  simp only [hit_any g]
  split <;> split <;> try decide
  next v w =>
    have:=mul_right_cancel₀ (sub_ne_zero.mpr li) (v.symm.trans w)
    exact False.elim ((by decide:(1:T)≠2) this)

#print axioms only_sum

end Torus.Pencil.Trio
