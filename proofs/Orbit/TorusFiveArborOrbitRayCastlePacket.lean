import TorusFiveArborOrbitRayCastleJoin
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


open Indicator

def Packet (r p d m t:ℕ):Prop :=
  ∃h:ℕ,0<h ∧ Supported m h ∧ Compels r p d h ∧ Labels m h t

theorem unit_packet (r p d t:ℕ):Packet r p d 1 t:=by
  refine ⟨1,by decide,fun l Q D=>(Q.ne_one (Nat.dvd_one.mp D)).elim,
    fun _ _ _ _=>one_dvd _,fun _=>(0,0),?_⟩
  intro i j k ij ik jk _
  exact ⟨fun h=>ij (Prod.ext h (Subsingleton.elim ..)),
    fun h=>ik (Prod.ext h (Subsingleton.elim ..)),
    fun h=>jk (Prod.ext h (Subsingleton.elim ..))⟩

theorem Packet.extend (V:m.Coprime n) (F:Packet r p d m t) (G:Packet r p d n (t*m)):
    Packet r p d (m*n) t:=by
  obtain ⟨x,X,I,B,L⟩:=F
  obtain ⟨y,Y,J,C,K⟩:=G
  have E:=(avoid I V)
  have D:=(avoid J E.symm).symm
  have Z:=(avoid J V.symm).symm
  refine ⟨x*y,Nat.mul_pos X Y,?_,B.mul C D,?_⟩
  · intro l Q W
    rcases Q.dvd_mul.mp W with H|H
    · exact dvd_mul_of_dvd_left (I _ Q H) _
    exact dvd_mul_of_dvd_right (J _ Q H) _
  have W:=Mix.mix (u:=t) (v:=0) ((V.mul_right Z).mul_left (E.mul_right D))
    (by simpa using L) (by simpa using K)
  simpa using W

theorem prime_packet (Q:q.Prime) (A:0<a) (P:p.Prime) (R:0<r) (D:q^a∣r)
    (W:129*(d/(r/q^a)+8*q^a)+257≤p) (T:2≤t) (L:t≤q^Nat.clog q (p+1-d/(r/q^a))):
    Packet r p d (q^a) t:=by
  obtain ⟨h,N,S,C,K⟩:=prime_reserve Q A P W T L
  exact ⟨h,N,S,C.lift R P.pos (Nat.pow_pos Q.pos) D le_rfl,K⟩
end Torus.High
