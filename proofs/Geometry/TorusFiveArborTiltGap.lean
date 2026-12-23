import TorusFiveArborTiltShortPower
import TorusFivePowerStep
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

open Torus.Pencil
open scoped Nat

theorem swapBound (hm:0<m) (hn:0<n):tau m n≤2*n:=by
  obtain ⟨f,H⟩:=tau_spec hm hn
  apply row_bound hn
  refine ⟨fun i=>(f i).swap,?_⟩
  rintro i j l ij il jl ⟨u,v,x,y,A,B,C,D⟩
  exact H _ _ _ ij il jl ⟨u,v,y,x,B,A,D,C⟩

theorem primaryOnly (hp:p.Prime) (a:ℕ) (hn:0<n):
    tau (p^a) n=tau (p^a) (p^(n.factorization p)):=by
  have E:ordProj[p] n * ordCompl[p] n=n:=Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have C:=Nat.coprime_ordCompl hp hn.ne'
  have H:=strip (p^a) (ordProj[p] n) (ordCompl[p] n)
    (Nat.pow_pos hp.pos) (Nat.ordProj_pos n p) (Nat.ordCompl_pos p hn.ne')
    ((C.pow_left _).mul_left (C.pow_left _))
  rwa [E] at H

theorem almostPower (hp:p.Prime) (ha:0<a)
    (lo:2*p^a≤tau (p^a) (p^b)+1):tau (p^a) (p^b)=2*p^a:=by
  let _:Fact p.Prime:=⟨hp⟩
  have hm:=Nat.pow_pos hp.pos (n:=a)
  have hn:=Nat.pow_pos hp.pos (n:=b)
  have ab:a≤b:=by
    by_contra! h
    have X:=Nat.pow_lt_pow_right hp.one_lt h
    have Y:=swapBound hm hn
    omega
  by_cases E:tau (p^a) (p^b)=2*p^a
  · exact E
  obtain ⟨f,H⟩:=tau_spec hm hn
  have:=tau_bound (p^a) (p^b)
  exact shortPower ha ab H (by rw [Fintype.card_fin];omega)

/-- At every prime-power width, missing just one point is impossible
    for the maximum, and the least period tests the full value. -/
theorem powerGap (hp:p.Prime) (ha:0<a) (hn:0<n):
    (2*p^a≤tau (p^a) n+1 ↔ exactFormula (p^a)∣n) ∧
    (tau (p^a) n=2*p^a ↔ exactFormula (p^a)∣n):=by
  rw [primaryOnly hp a hn]
  have E:tau (p^a) (p^(n.factorization p))=2*p^a ↔ exactFormula (p^a)∣n:=by
    rw [power_full_iff hp ha]
    conv => rhs; rw [power_index hp ha]
    exact (hp.pow_dvd_iff_le_factorization hn.ne').symm
  exact ⟨⟨fun x=>E.mp (almostPower hp ha x),fun h=>by rw [E.mpr h];omega⟩,E⟩

#print axioms powerGap

end Torus.Projection
