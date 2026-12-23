import TorusFiveDuplexPeak
namespace Torus.Duplex
open Ovals Extension
variable {p a b j : ℕ}

open Finset

theorem no_corner (hp:p.Prime) (big:41≤p) (no:¬Corner p) :
    exactFormula (6*p)=baseHeight p*6*p^2 ∨ exactFormula (6*p)=baseHeight p*12*p^2 := by
  obtain ⟨d,h,e⟩ := six_choices hp big
  rw [add_comm 1] at e
  change exactFormula (6*p)=p^2*baseHeight p*d at e
  have g := lower hp big
  rw [peak,ite_eq_right no,e,mul_comm (baseHeight p*6),←mul_assoc] at g
  have hd := (Nat.mem_divisors.mp h).1
  have := hp.pos
  have DVD : 6∣d := (Nat.mul_dvd_mul_iff_left (by unfold baseHeight; positivity : 0<p^2*baseHeight p)).mp g
  obtain ⟨r,rfl⟩ := DVD
  have le : 6*r≤12 := Nat.le_of_dvd (by decide) hd
  have pos := Nat.pos_of_dvd_of_pos hd (by decide)
  rw [e]
  rcases (show r=1 ∨ r=2 by omega) with f|f
  · left; rw [f];ring
  · right; rw [f];ring

theorem no_corner_exact (hp:p.Prime) (big:41≤p) (no:¬Corner p) (room:3*(p+1)≤2*2^lo p) :
    exactFormula (6*p)=baseHeight p*6*p^2 := by
  have w := (sandwich (m:=6) (by decide) hp (by omega) (six_range big)).2
  have u : Nat.clog 2 (3*(p+1))≤lo p+1 :=
    (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (by rw [pow_succ'];exact room)
  have v : Nat.clog 3 (2*(p+1))≤mid p+1 :=
    (Nat.clog_le_iff_le_pow (by decide:1<3)).mpr (by rw [pow_succ'];have := east_bound p;omega)
  rw [hi,six_factors,prod_pair (by decide),six_comp2,six_comp3,six_binary,six_ternary,
    show 6/2^1=3 by decide,show 6/3^1=2 by decide] at w
  have h := lower hp big
  rw [peak,ite_eq_right no] at h
  apply Nat.dvd_antisymm _ h
  apply w.trans
  rw [baseHeight,show 2^lo p*3^(mid p+1)*6*p^2=p^2*(2^(lo p+1)*3^(mid p+2)) by ring]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem width282 (n:ℕ) (hn:0<n) (cn:Nat.Coprime 47 n) :
    tau 282 (n*47)=288 ↔ 15552∣n :=
  all_heights (p:=47) (by decide) (by decide) (by decide) hn cn

theorem width282_peak : IsLeast {T:ℕ | 0<T ∧ PeakPeriod 47 T} 15552 := by
  have h := peak_least (p:=47) (by decide) (by decide)
  rw [peak,ite_eq_left (corner (p:=47) (by decide) (by decide) (by decide))] at h
  exact h

theorem width402 (n:ℕ) (hn:0<n) (cn:Nat.Coprime 67 n) :
    tau 402 (n*67)=408 ↔ 31104∣n :=
  all_heights (p:=67) (by decide) (by decide) (by decide) hn cn

#print axioms no_corner
#print axioms no_corner_exact
#print axioms width282
#print axioms width282_peak
#print axioms width402
end Torus.Duplex
