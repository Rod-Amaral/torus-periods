import TorusFiveArborZipFork
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

namespace Interleave
open Torus.Digits Torus.Compression.Pivot
variable {X Y Z U V:ℤ} {c h r u v w:ℕ} {P Q R:Point}

variable {s f g:ℕ}

structure Joint (a p h x y u r t s:ℕ):Prop where
  xlt:x<2^(a+1)
  ylt:y<2^(a+1)
  ult:u<2^(a+1)
  rlt:r<p
  tlt:t<p
  slt:s<p
  xy:r=t → x≠y
  yu:t=s → y≠u
  ux:s=r → u≠x
  bin:Blue a h x y u r t s
  odd:Red p h x y u r t s

omit [Fact p.Prime] in
theorem Joint.cycle (H:Joint a p h x y u r t s):Joint a p h y u x t s r:=
  ⟨H.ylt,H.ult,H.xlt,H.tlt,H.slt,H.rlt,H.yu,H.ux,H.xy,turn H.bin,turn H.odd⟩

omit [Fact p.Prime] in
theorem Joint.fixed_bits (H:Joint a p h x y u r t s) (P:p≤2^h)
    (G:r=t) (E:(2:ℤ)^(i+1)∣(y:ℤ)-x):
    (2:ℤ)^(i+1)∣(u:ℤ)-x ∧ (2*h≤ i → r=s):=by
  obtain ⟨j,J,V⟩:=order (p:=2) (bound_diff H.xlt H.ylt (H.xy G))
  have D:i+1≤j:=le_of_not_gt fun T=>V.2 ((pow_dvd_pow _ T).trans E)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  subst t
  have B:=near H.bin (by omega:j<a) V (H.rlt.trans_le P) (H.slt.trans_le P)
  exact ⟨(pow_dvd_pow _ D).trans B,fun I=>fixed H.bin (by omega:j<a) V
    (H.rlt.trans_le P) (H.slt.trans_le P) (by omega)⟩

omit [Fact p.Prime] in
theorem Joint.no_near (H:Joint a p h x y u r t s) (P:p≤2^h) (G:r=t)
    (F:Fork k x y u):False:=by
  obtain ⟨_,_,E,K⟩:=F
  exact K.2 (H.fixed_bits P G E).1

theorem Joint.no_fork (H:Joint a p h x y u r t s) (P:p≤2^h)
    (F:Fork (2*h+1) x y u):False:=by
  obtain ⟨i,I,E,K⟩:=F
  exact K.2 (H.fixed_bits P (red_pair H.odd H.rlt H.tlt I E K) E).1

omit [Fact p.Prime] in
theorem Joint.not_same (H:Joint a p h x y u r t s) (P:p≤2^h) (G:r=t) (L:t=s):False:=by
  rcases fork (a+1) x y u with V|F|F|F
  · exact bound_diff H.xlt H.ylt (H.xy G) V.1
  · exact H.no_near P G F
  · exact H.cycle.no_near P L F
  exact H.cycle.cycle.no_near P (G.trans L).symm F

theorem Joint.no_line (H:Joint a p h x y u r t s) (P:p≤2^h):False:=by
  rcases fork (2*h+1) x y u with ⟨V,W⟩|F|F|F
  · rcases red_three H.odd H.rlt H.tlt H.slt V W with G|G|G
    · exact H.not_same P G (G.symm.trans ((H.fixed_bits P G V).2 le_rfl))
    · have D:(2:ℤ)^(2*h+1)∣(u:ℤ)-y:=by simpa using dvd_sub W V
      exact H.not_same P ((H.cycle.fixed_bits P G D).2 le_rfl).symm G
    have D:(2:ℤ)^(2*h+1)∣(x:ℤ)-u:=by simpa using dvd_neg.mpr W
    exact H.cycle.not_same P ((H.cycle.cycle.fixed_bits P G D).2 le_rfl).symm G
  · exact H.no_fork P F
  · exact H.cycle.no_fork P F
  exact H.cycle.cycle.no_fork P F

end Interleave

end Torus.Chain.Canopy
