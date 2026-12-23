import TorusFiveArborDenseRange
namespace Torus.Interleave.Denser
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
theorem period293 : SetPeriod (2^40*293) (2^87*293^6) := by
  have full:=hybrid_full (a:=40) (p:=293) (t:=9) (l:=4) (n:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=start_period (a:=40) (p:=293) (k:=4) (by decide) (by decide +kernel) (by decide)
    full (by decide)
  rwa [show 2*40-2+Nat.clog 2 (293+1)=87 by decide] at h

theorem period337 : SetPeriod (2^41*337) (2^89*337^6) := by
  have full:=hybrid_full (a:=41) (p:=337) (t:=9) (l:=4) (n:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=start_period (a:=41) (p:=337) (k:=4) (by decide) (by decide +kernel) (by decide)
    full (by decide)
  rwa [show 2*41-2+Nat.clog 2 (337+1)=89 by decide] at h

theorem period2297 : SetPeriod (2^66*2297) (2^142*2297^7) := by
  have full:=hybrid_full (a:=66) (p:=2297) (t:=14) (l:=5) (n:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=start_period (a:=66) (p:=2297) (k:=5) (by decide) (by decide +kernel) (by decide)
    full (by decide)
  rwa [show 2*66-2+Nat.clog 2 (2297+1)=142 by decide] at h

theorem period2579 : SetPeriod (2^67*2579) (2^144*2579^7) := by
  have full:=hybrid_full (a:=67) (p:=2579) (t:=14) (l:=5) (n:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=start_period (a:=67) (p:=2579) (k:=5) (by decide) (by decide +kernel) (by decide)
    full (by decide)
  rwa [show 2*67-2+Nat.clog 2 (2579+1)=144 by decide] at h

theorem period4093 : SetPeriod (2^71*4093) (2^152*4093^7) := by
  have full:=hybrid_full (a:=71) (p:=4093) (t:=14) (l:=5) (n:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=start_period (a:=71) (p:=4093) (k:=5) (by decide) (by decide +kernel) (by decide)
    full (by decide)
  rwa [show 2*71-2+Nat.clog 2 (4093+1)=152 by decide] at h

end Torus.Interleave.Denser
