import TorusFiveArborOrbitRayTally
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}


theorem paint_limit (H:Paint 3 (3^(b+1)) t N) (A:0<b) (T:2≤t):N≤fullLimit b t:=by
  by_contra! L
  have P:3≤3^b:=Nat.le_self_pow A.ne' _
  have E:t+4<N:=by unfold fullLimit limit at L;split_ifs at L <;>omega
  obtain ⟨f,w,Q⟩:=H
  have M:¬Form b t (Fintype.card (Fin N)):=by
    rw [Fintype.card_fin];exact fun R=>L.not_ge R.best
  choose d g B using thin Q T (by rw [Fintype.card_fin];exact E) M
  have C:=thin_count Q (by rw [Fintype.card_fin];omega) B
  rw [Fintype.card_fin] at C
  unfold fullLimit limit at L
  split_ifs at L <;>omega

theorem paint_iff (A:0<b) (T:2≤t):Paint 3 (3^(b+1)) t N ↔ N≤fullLimit b t:=
  ⟨fun H=>paint_limit H A T,fun L=>((exact_packing b t N).mpr L).paint⟩

end Torus.Near.Trit
