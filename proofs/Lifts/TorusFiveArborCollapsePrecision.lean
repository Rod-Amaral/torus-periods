import TorusFiveArborCollapseDepth
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

theorem precision (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (hm:0<m) (co:m.Coprime (p^a)) (hn:0<n)
    (H:Cap (m*p^a) n f) (J:2*(m*p^a)≤V.card+d)
    (U:Local m u) (W:Local (p^a) w)
    (I:i∈pick (p^a) w f (pick m u f V)) (K:j∈pick (p^a) w f (pick m u f V))
    (N:i≠j) (R:(p:ℤ)^b∣(f j).2-(f i).2):
    2*a+b≤n.factorization p+(if p=2 then 1 else 0):=by
  obtain ⟨t,c,P,Q⟩:=two_hit U (mem_filter.mp I).1 (mem_filter.mp K).1
  let S:=pick m (fun y=>t*y+c) f V
  have B:Slice m f S:=⟨t,c,fun _ L=>(mem_filter.mp L).2⟩
  have Y:i∈S:=mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp I).1).1,P⟩
  have Z:j∈S:=mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp K).1).1,Q⟩
  obtain ⟨x,y,F,G⟩:=two_hit W I K
  have A:Abundant (m*p^a) 2 d f V:=⟨cap_bound (Nat.mul_pos hm (Nat.pow_pos hp.pos)) H,
    by rwa [mul_comm _ 2]⟩
  have L:p^a*2≤S.card+d:=(A.reduce hm (Nat.pow_pos hp.pos) co t c).2
  obtain ⟨r,T,E,O⟩:=any_cut hp ha D L Y Z N hn (on_slice co hn H B) F G R
  rw [E,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) T.ne',add_apply,
    Nat.factorization_pow_self hp]
  by_contra! M
  have:=gap hp ha T (by split_ifs at * <;>omega)
  omega

theorem digits (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (hm:0<m) (co:m.Coprime (p^a)) (hn:0<n)
    (H:Cap (m*p^a) n f) (J:2*(m*p^a)≤V.card+d)
    (U:Local (m*p^a) u) (I:i∈pick (m*p^a) u f V)
    (K:j∈pick (m*p^a) u f V) (N:i≠j)
    (R:(f i).2≡(f j).2 [ZMOD ↑(p^b:ℕ)]):
    2*a+b≤n.factorization p+(if p=2 then 1 else 0):=by
  rw [pick_mul co (u:=u) (v:=u) (fun _=>.refl _) (fun _=>.refl _)] at I K
  rw [Nat.cast_pow,Int.modEq_iff_dvd] at R
  exact precision hp ha D hm co hn H J (U.restrict (dvd_mul_right _ _))
    (U.restrict (dvd_mul_left _ _)) I K N R

theorem monotonic (hp:p.Prime) (L:b≤a):edge p b≤edge p a:=by
  unfold edge Offset.Pool.Full.Threshold.boundary
  exact Nat.sub_le_sub_right (Nat.add_le_add (Nat.pow_le_pow_right hp.pos (by omega))
    (Nat.pow_le_pow_right hp.pos (by omega))) _

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
