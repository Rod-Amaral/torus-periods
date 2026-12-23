import TorusFiveArborCollapseParity
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

open Torus.Pencil
open scoped Nat

theorem binary (ha:2≤a) (hn:0<n):
    2*2^a<tau (2^a) n+edge 2 a ↔ exactFormula (2^a)∣n:=by
  constructor
  · intro K
    rw [formula_binary a (by omega),Nat.prime_two.pow_dvd_iff_le_factorization hn.ne']
    by_contra! L
    exact K.not_ge (gap Nat.prime_two ha hn (by simp;omega))
  intro K
  have E:=(powerGap Nat.prime_two (by omega:0<a) hn).2.mpr K
  have B:=Nat.pow_le_pow_right (by decide:0<2) (by omega:1≤a/2)
  have C:=Nat.pow_le_pow_right (by decide:0<2) (by omega:1≤a-a/2)
  rw [E,edge,Offset.Pool.Full.Threshold.boundary]
  omega

theorem binary_sets (ha:2≤a) (hn:0<n):
    (∃k,2*2^a<k+edge 2 a ∧ HasSet (2^a) n k) ↔ HasSet (2^a) n (2*2^a):=by
  have G:=tau_isGreatest (Nat.one_lt_pow (by omega:a≠0) (by decide:1<2)) hn
  have E:=(powerGap Nat.prime_two (by omega:0<a) hn).2
  have Q:=binary ha hn
  constructor
  · rintro ⟨k,K,H⟩
    have B:=G.2 (show k∈{x|HasSet (2^a) n x} from H)
    have R:=E.mpr (Q.mp (by omega))
    rw [←R];exact G.1
  intro H
  have B:=G.2 (show 2*2^a∈{x|HasSet (2^a) n x} from H)
  exact ⟨_,Q.mpr (E.mp (le_antisymm (tau_bound _ _) B)),G.1⟩

theorem product_gap (hp:p.Prime) (ha:2≤a) (hm:0<m) (co:m.Coprime p)
    (hn:0<n) (L:n.factorization p+(if p=2 then 2 else 1)≤2*a):
    tau (m*p^a) n+m*edge p a≤2*(m*p^a):=by
  let b:=n.factorization p
  let s:=ordCompl[p] n
  have E:s*p^b=n:=Nat.div_mul_cancel (Nat.ordProj_dvd n p)
  have U:=Nat.coprime_ordCompl hp hn.ne'
  have C:((p^a)*(p^b)).Coprime (m*s):=
    ((co.symm.mul_right U).pow_left _).mul_left ((co.symm.mul_right U).pow_left _)
  have B:tau (m*p^a) n≤m*tau (p^a) (p^b):=by
    obtain ⟨t,W,K⟩:=upper (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) hm
      (Nat.ordCompl_pos p hn.ne') C
      (tau_spec (Nat.mul_pos (Nat.pow_pos hp.pos) hm)
        (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.ordCompl_pos p hn.ne')))
    rw [mul_comm (p^a),mul_comm (p^b),E] at K
    exact K.trans (Nat.mul_le_mul_left _ (le_tau (Nat.pow_pos hp.pos) W))
  have R:=Nat.mul_le_mul_left m (below hp ha L)
  rw [mul_add,mul_left_comm m 2] at R
  exact (Nat.add_le_add_right B _).trans R

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
