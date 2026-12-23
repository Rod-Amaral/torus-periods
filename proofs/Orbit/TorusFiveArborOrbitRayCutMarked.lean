import TorusFiveArborOrbitRayCutMark
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem mark_top (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (H:Returns (Mark q a p) T):
    Period (q^a*p) (2*(q^a*p)) T:=by
  refine ⟨H.1,fun n N=>?_⟩
  have D:=mark_square Q A P V C H
  have Y:p^2∣n ↔ p^2∣n+T:=Nat.dvd_add_iff_left D
  by_cases F:p^2∣n
  · have U:=H.2 n N
    unfold Mark level at U
    rwa [ite_eq_left F,ite_eq_left (Y.mp F)] at U
  have U:=mt Y.mpr F
  exact iff_of_false (mt (top_needs_p Q a P V (Nat.add_pos_left N _)) U)
    (mt (top_needs_p Q a P V N) F)

theorem mark_of_full (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (H:SetPeriod (q^a*p) T):Returns (Mark q a p) T:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have F:=(setPeriod_iff K).mp H
  have J:=top_value K (of_period F _)
  have D:=top_needs_p Q a P V F.1 J.ge
  have U:=top_needs_q Q A P C F.1 J.ge
  refine ⟨F.1,fun n N=>?_⟩
  unfold Mark level
  simp only [←Nat.dvd_add_iff_left D,←Nat.dvd_add_iff_left U,F.2 n N]

theorem mark_plane (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (H:Returns (Mark q a p) T)
    (N:0<n) (G:T.factorization q≤n.factorization q) (L:tau p n=p+1):
    Saturated (q^a*p) n:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have U:=top_needs_q Q A P C H.1 (top_value K (mark_top Q A P V C H)).ge
  have W:¬p^2∣n:=by
    intro X
    have I:=mono_height P.one_lt (Nat.pow_pos P.pos) X
    rw [full_square P V,L] at I
    omega
  have D:ordProj[q] T∣n:=(Q.pow_dvd_iff_le_factorization N.ne').mpr G
  have Y:q∣n:=(dvd_pow_self _ (Q.factorization_pos_of_dvd H.1.ne' U).ne').trans D
  let s:=n/ordProj[q] T
  have Z:0<s:=Nat.div_pos (Nat.le_of_dvd N D) (Nat.ordProj_pos _ _)
  have E:s*ordProj[q] T=n:=Nat.div_mul_cancel D
  obtain ⟨k,X⟩:=revisit Q Z H.1 ((period (p*q^a)).factorization q)
  rw [E] at X
  have R:=Nat.add_pos_left N (T*k)
  have J:=mark_square Q A P V C H
  have W':¬p^2∣n+T*k:=mt (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left J k)).mpr W
  have Y':q∣n+T*k:=Nat.dvd_add Y (dvd_mul_of_dvd_left U k)
  have B:=working_period (m:=p*q^a) (by rwa [mul_comm])
  have F:=restore_all Q A P.pos C.symm R (of_period B _)
    ((Q.pow_dvd_iff_le_factorization R.ne').mp ((dvd_mul_left ..).trans X))
  have J':IsPeriod p T:=by
    have B':=formula_odd_prime p P V
    apply (setPeriod_iff P.one_lt).mp
    rw [period_iff_formula_dvd P.one_lt,B']
    exact ⟨H.1,J⟩
  rw [J'.multiple N k,L,mul_comm p (q^a)] at F
  have M:=H.shift N k
  unfold Mark level at M
  rw [ite_eq_right W',ite_eq_left Y',ite_eq_right W,ite_eq_left Y] at M
  rw [mul_comm (q^a)]
  refine ⟨q,a,p,Q,A,P.pos,C.symm,rfl,le_antisymm (projection Q P.pos N _) ?_⟩
  rw [L,mul_comm p]
  exact M.mp F.ge

end Torus.ArcHeight
