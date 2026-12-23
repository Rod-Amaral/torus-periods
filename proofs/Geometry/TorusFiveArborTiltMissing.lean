import TorusFiveArborTiltGap
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

open Torus.Pencil
open scoped Nat

theorem nearFullSet (hp:p.Prime) (ha:0<a) (hn:0<n):
    HasSet (p^a) n (2*p^a-1) ↔ HasSet (p^a) n (2*p^a):=by
  have hm:=Nat.one_lt_pow ha.ne' hp.one_lt
  constructor
  · intro S
    have X:2*p^a-1≤tau (p^a) n:=(tau_isGreatest hm hn).2 S
    have E:=(powerGap hp ha hn).2.mpr ((powerGap hp ha hn).1.mp (by omega))
    rw [←E]
    exact (tau_isGreatest hm hn).1
  intro S
  obtain ⟨f,H⟩:=(hasSet_iff hm hn).mp S
  let e:=Fin.castLE (show 2*p^a-1≤2*p^a by omega)
  have I:Function.Injective e:=fun _ _ h=>Fin.ext (congrArg (fun t:Fin (2*p^a)=>t.val) h)
  exact (hasSet_iff hm hn).mpr ⟨f ∘ e,fun _ _ _ a b c=>H _ _ _ (I.ne a) (I.ne b) (I.ne c)⟩

theorem nearFullPeriod (hp:p.Prime) (ha:0<a) (hn:0<n):
    HasSet (p^a) n (2*p^a-1) ↔ exactFormula (p^a)∣n:=by
  have hm:=Nat.one_lt_pow ha.ne' hp.one_lt
  rw [nearFullSet hp ha hn,←(powerGap hp ha hn).2]
  constructor
  · exact fun S=>le_antisymm (tau_bound _ _) ((tau_isGreatest hm hn).2 S)
  intro E
  rw [←E]
  exact (tau_isGreatest hm hn).1

theorem missingBlock (hp:p.Prime) (ha:0<a) (hr:0<r) (co:r.Coprime p)
    (hn:0<n) (lost:¬exactFormula (p^a)∣n):
    tau (r*p^a) n+2*r≤2*(r*p^a):=by
  let b:=n.factorization p
  let s:=ordCompl[p] n
  have E:s*p^b=n:=Nat.div_mul_cancel (Nat.ordProj_dvd n p)
  have U:=Nat.coprime_ordCompl hp hn.ne'
  have C:((p^a)*(p^b)).Coprime (r*s):=
    ((co.symm.mul_right U).pow_left _).mul_left ((co.symm.mul_right U).pow_left _)
  have B:tau (r*p^a) n≤r*tau (p^a) (p^b):=by
    obtain ⟨t,W,L⟩:=upper (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) hr
      (Nat.ordCompl_pos p hn.ne') C
      (tau_spec (Nat.mul_pos (Nat.pow_pos hp.pos) hr)
        (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.ordCompl_pos p hn.ne')))
    rw [mul_comm (p^a),mul_comm (p^b),E] at L
    exact L.trans (Nat.mul_le_mul_left _ (le_tau (Nat.pow_pos hp.pos) W))
  have X:=mt (powerGap hp ha hn).1.mp lost
  rw [primaryOnly hp a hn] at X
  have R:=Nat.mul_le_mul_left r (show tau (p^a) (p^b)+2≤2*p^a by unfold b;omega)
  rw [mul_add,mul_comm r 2,mul_left_comm r 2] at R
  omega

#print axioms nearFullSet
#print axioms nearFullPeriod
#print axioms missingBlock

end Torus.Projection
