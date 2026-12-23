import TorusFiveArborOrbitRaySix
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near
variable {p a b k t n d L:ℕ}

def shortage (b p:ℕ):=2*(3*(p+1)-Trit.limit b (p+1))

theorem extra_at_edge (P:p.Prime) (Y:273*shortage b p+414≤p) (R:ArcRoom 6 p (shortage b p))
    (T:2^a+2*3^b<4*(p+1-shortage b p) ∨ 9*2^a+13*3^b<30*(p+1-shortage b p))
    (H:IsPeriod (6*p) L):a<L.factorization 2:=by
  by_contra! h
  have B:=Trit.prime_lower (b:=b) P (by omega) (by unfold shortage Trit.limit at Y;omega)
  have D:=small_two P (by omega) H h b
  have F:=six_cover (a:=a) (b:=b) P Y R (by unfold shortage;omega)
  omega

theorem middle (T:3^b<p+1) (E:2*(p+1)≤3*3^b):
    mid p=b+1 ∧ 2*(p+1)≤3^mid p:=by
  have A:¬mid p≤b:=fun w=>T.not_ge ((east_bound p).trans (Nat.pow_le_pow_right (by decide) w))
  have C:mid p≤b+1:=(Nat.clog_le_iff_le_pow (by decide:1<3)).mpr (by rw [pow_succ];omega)
  have D:mid p=b+1:=by omega
  exact ⟨D,by rw [D,pow_succ];omega⟩

theorem edge_formula (P:p.Prime) (Y:273*shortage b p+414≤p) (R:ArcRoom 6 p (shortage b p))
    (T:3^b<p+1) (E:2*(p+1)≤3*3^b) (W:3*(p+1)≤2*2^lo p)
    (Q:2^lo p+2*3^b<4*(p+1-shortage b p) ∨ 9*2^lo p+13*3^b<30*(p+1-shortage b p)):
    exactFormula (6*p)=baseHeight p*2*p^2:=by
  have H:=closed_all_widths (6*p) (by omega)
  rw [detFormula_eq] at H
  exact Nat.dvd_antisymm (ceiling P (by omega) W (middle T E).2)
    (extra P (by omega) (extra_at_edge P Y R Q ((setPeriod_iff (by omega)).mp H.1.1)))

theorem edge_least (P:p.Prime) (Y:273*shortage b p+414≤p) (R:ArcRoom 6 p (shortage b p))
    (T:3^b<p+1) (E:2*(p+1)≤3*3^b) (W:3*(p+1)≤2*2^lo p)
    (Q:2^lo p+2*3^b<4*(p+1-shortage b p) ∨ 9*2^lo p+13*3^b<30*(p+1-shortage b p)):
    IsLeast {L|SetPeriod (6*p) L} (baseHeight p*2*p^2) ∧
      ∀L,SetPeriod (6*p) L → baseHeight p*2*p^2∣L:=by
  have H:=closed_all_widths (6*p) (by omega)
  rwa [detFormula_eq,edge_formula P Y R T E W Q] at H

end Torus.Duplex.Partial
