import TorusFiveArborRealEdge
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

open Torus.Compression.Pivot.Majority.Rays.Fan
open Offset Offset.Pool Offset.Pool.Full Offset.Pool.Full.Threshold
variable {i j : ι} {g:ι→Point}

theorem small_edge (hp:p.Prime) (ha:2≤a):2*edge p a≤p^a:=by
  let _:Fact p.Prime:=⟨hp⟩
  have:=twice (p:=p) ha
  rw [edge]
  omega

theorem strong (hp:p.Prime) (ha:2≤a) (hm:0<m) (co:m.Coprime (p^a))
    (H:Cap (m*p^a) n f) (S:Slice m f V) (J:2*p^a<V.card+edge p a):
    Near.Split p a f V:=by
  have W:=Nat.pow_le_pow_right hp.pos ha
  have L:=hp.two_le
  have R:2*p≤p^a:=le_trans (Nat.mul_le_mul_right p L) (by rwa [sq] at W)
  have:=small_edge hp ha
  obtain ⟨g,l,z,E,i,I,j,T,U⟩:=normalize hp H (V:=V) (by omega)
  have B:=slice_bound hm (Nat.pow_pos hp.pos) co H S E
  obtain ⟨w,W⟩:=split_above hp ha B J I T U
  refine ⟨w,?_⟩
  intro i I j T A D
  obtain ⟨X,Y⟩:=W i I j T A D
  rw [Near.Apart,(E _ I).1,(E _ T).1,(E _ I).2,(E _ T).2,add_sub_add_right_eq_sub,←mul_sub]
  exact ⟨X,fun d G M=>dvd_mul_of_dvd_right (Y d G M) _⟩

theorem at_power (hp:p.Prime) (ha:2≤a) (H:Cap (p^a) n f)
    (J:2*p^a<V.card+edge p a):Near.Split p a f V:=by
  have S:Slice 1 f V:=⟨0,0,fun _ _=>by simp [Pass,Int.modEq_iff_dvd]⟩
  exact strong hp ha (by decide : 0<1) (Nat.coprime_one_left _) (by rwa [one_mul]) S J

theorem large_729 (H:Cap 729 n f) (J:1406<V.card):Near.Split 3 6 f V:=by
  exact at_power Nat.prime_three (by decide) H (by change 1458<V.card+52;omega)

end Genuine

end Torus.Projection.Energy.Fill
