import TorusFiveArborCollapseDigit
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

theorem large (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (J:p^a*2≤V.card+d):2<V.card:=by
  have:=small_edge hp ha
  have B:2^2≤p^a:=(Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos ha)
  omega

theorem divides (hp:p.Prime) (H:Cap (p^a) n f) (J:2<V.card):p∣n:=by
  by_contra Z
  obtain ⟨i,j,k,_,_,_,N,U,W⟩:=two_lt_card_iff.mp J
  have C:(p^a*1).Coprime (1*n):=by simpa using (hp.coprime_iff_not_dvd.mpr Z).pow_left a
  apply H _ _ _ N U W
  rw [←mul_one (p^a),←one_mul n,Torus.split C]
  exact ⟨⟨(f j).1-(f i).1,(f k).1-(f i).1,1,0,by simp,by simp [Int.modEq_iff_dvd],
    by simp,by simp [Int.modEq_iff_dvd]⟩,⟨(f j).2-(f i).2,(f k).2-(f i).2,0,1,
    by simp [Int.modEq_iff_dvd],by simp,by simp [Int.modEq_iff_dvd],by simp⟩⟩

theorem scale_down (H:Cap m (p*n) (fun i:V=>f i)) (_I:i∈V)
    (E:∀j∈V,Near.digit p f i=Near.digit p f j):HasCap m n V.card:=by
  have B (j:V):∃y:ℤ,(f j).2=p*y+(f i).2:=by
    obtain ⟨y,Y⟩:=Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (E j j.2))
    exact ⟨y,by omega⟩
  choose z T using B
  let e:Fin V.card≃V:=(Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  refine ⟨fun j=>((f (e j)).1,z (e j)),?_⟩
  intro j k l N U W L
  obtain ⟨s,t,u,v,A,B,C,D⟩:=L
  apply H _ _ _ (e.injective.ne N) (e.injective.ne U) (e.injective.ne W)
  refine ⟨s,t,u,p*v,A,?_,C,?_⟩
  · rw [T,T,add_sub_add_right_eq_sub,←mul_sub,mul_left_comm s,Nat.cast_mul]
    exact B.mul_left'
  rw [T,T,add_sub_add_right_eq_sub,←mul_sub,mul_left_comm t,Nat.cast_mul]
  exact D.mul_left'

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
