import TorusFiveArborOrbitRaySignalPass
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem supported_period (m:ℕ):Supported m (period m):=fun _ Q D=>prime_of_period Q D

theorem working_period (hm:1<m):IsPeriod m (period m):=
  ⟨period_pos _,fun n hn=>periodic _ n hm hn⟩

theorem some_prime (hm:1<m):∃q,q∈m.primeFactors:=by
  obtain ⟨q,Q,D⟩:=Nat.exists_prime_and_dvd (by omega:m≠1)
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨Q,D,by omega⟩⟩

theorem same_gcd (hm:1<m) (H:IsPeriod m u) (S:Supported m u) (P:Pass m u T)
    (hn:0<n) (I:∀d:ℕ,d∣T→(d∣n↔d∣k)) (B:¬Saturated m n):n.gcd u=k.gcd u:=by
  have E:n.gcd u∈exceptions m u:=
    mem_exceptions.mpr ⟨Nat.gcd_dvd_right ..,H.1.ne',mt (signal_gcd hm H hn).mpr B⟩
  obtain ⟨p,L⟩:=some_prime hm
  have D:n.gcd u∣T:=(dvd_mul_right ..).trans (P _ E p L)
  have J:n.gcd u∣k:=(I _ D).mp (Nat.gcd_dvd_left ..)
  obtain ⟨t,Z⟩:=Nat.dvd_gcd J (Nat.gcd_dvd_right n u)
  by_cases W:t=1
  · rw [Z,W,mul_one]
  obtain ⟨q,Q,Y⟩:=Nat.exists_prime_and_dvd W
  have X:n.gcd u*q∣k.gcd u:=by rw [Z];exact Nat.mul_dvd_mul_left _ Y
  have M:=(dvd_mul_left ..).trans (X.trans (Nat.gcd_dvd_right ..))
  have F:=Nat.mem_primeFactors.mpr ⟨Q,S q Q M,by omega⟩
  have G:=(I _ (P _ E q F)).mpr (X.trans (Nat.gcd_dvd_left ..))
  have U:=Nat.dvd_gcd G (X.trans (Nat.gcd_dvd_right ..))
  have R:=Nat.gcd_pos_of_pos_left u hn
  have O:n.gcd u*q∣n.gcd u*1:=by rwa [mul_one]
  exact (Q.ne_one (Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left R).mp O))).elim

theorem pass_iff (hm:1<m) (H:IsPeriod m u) (S:Supported m u):
    SetPeriod m T ↔ 0<T ∧ Pass m u T:=by
  refine ⟨fun F=>⟨((setPeriod_iff hm).mp F).1,pass hm ((setPeriod_iff hm).mp F) S⟩,?_⟩
  rintro ⟨A,P⟩
  apply (indicator_iff hm).mp
  refine ⟨A,fun n hn=>?_⟩
  have J:=Nat.add_pos_left hn T
  have I (d:ℕ) (D:d∣T):d∣n↔d∣n+T:=Nat.dvd_add_iff_left D
  constructor
  · intro K
    by_contra W
    have Z:=same_gcd hm H S P hn I W
    apply W
    rw [signal_gcd hm H hn,Z,←signal_gcd hm H J]
    exact K
  intro K
  by_contra W
  have Z:=same_gcd hm H S P J (fun d D=>(I d D).symm) W
  apply W
  rw [signal_gcd hm H J,Z,←signal_gcd hm H hn]
  exact K

end Torus.Indicator
