import TorusFiveArborOrbitRayCastleMix
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


open Indicator

theorem Compels.lift (F:Compels r p d h) (M:0<m) (P:0<p) (R:0<r)
    (D:r∣m) (W:x/(m/r)≤d):Compels m p x h:=by
  intro s N C T
  have B:=shrunk M P N D R T
  exact F s N (C.of_dvd_left (Nat.mul_dvd_mul_right D s)) (by omega)

theorem avoid (U:Supported r h) (C:r.Coprime s):h.Coprime s:=by
  apply Nat.coprime_of_dvd
  intro q Q D V
  exact Q.coprime_iff_not_dvd.mp (C.of_dvd_left (U _ Q D)) V

def Reserve (r p d t:ℕ):Prop :=
  ∃h:ℕ,0<h ∧ Supported r h ∧ Compels r p d h ∧ Labels r h t

theorem Reserve.mono (F:Reserve r p d t) (U:u≤t):Reserve r p d u:=by
  obtain ⟨h,N,S,C,L⟩:=F
  exact ⟨h,N,S,C,L.mono U⟩

theorem prime_reserve (Q:q.Prime) (A:0<a) (P:p.Prime)
    (W:129*(d+8*q^a)+257≤p) (T:2≤t) (L:t≤q^Nat.clog q (p+1-d)):
    Reserve (q^a) p d t:=by
  let k:=target q a (Nat.clog q (p+1-d)-1)
  have Y:=Nat.pow_pos Q.pos (n:=a)
  refine ⟨q^k,Nat.pow_pos Q.pos,fun l C D=>?_,?_,?_⟩
  · exact dvd_pow (C.dvd_of_dvd_pow D) A.ne'
  · apply needs Q P Y A (dvd_refl _)
    · rwa [Nat.div_self Y,Nat.div_one]
    rw [Nat.div_self Y,Nat.div_one]
    exact le_rfl
  apply (Tall.label_capacity Q A T).mpr
  exact Nat.add_le_add_left (Nat.sub_le_sub_right ((Nat.clog_le_iff_le_pow Q.one_lt).mpr L) 1) _
end Torus.High
