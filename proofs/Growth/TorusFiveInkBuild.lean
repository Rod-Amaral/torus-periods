import TorusFiveInkSiteCap
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

theorem Kit.build (W:Kit t d a b) :
    ∃ f : Fin t × Site → Point, Represents 26 (2^(a+2)*13^(b+1)) f := by
  have cop:Nat.Coprime 2 13:=by decide
  have co:Nat.Coprime (2*2^(a+2)) (13*13^(b+1)):=
    (cop.mul_left (cop.pow_left _)).mul_right ((cop.mul_left (cop.pow_left _)).pow_right _)
  have lift (i:Fin t × Site) := glue co (W.west i.1 i.2) (W.east i.1 i.2)
  refine ⟨fun i=>Classical.choose (lift i),?_⟩
  intro i j k L ij ik jk
  obtain ⟨ia,ib,ic,id⟩:=Classical.choose_spec (lift i)
  obtain ⟨ja,jb,jc,jd⟩:=Classical.choose_spec (lift j)
  obtain ⟨ka,kb,kc,kd⟩:=Classical.choose_spec (lift k)
  obtain ⟨L₁,L₂⟩:=(split co _ _ _).mp L
  have A:=flat (line_congr ia ib ja jb ka kb L₁)
  have B:=flat (line_congr ic id jc jd kc kd L₂)
  exact ⟨W.apart i j k A B ij ik jk,
    (W.apart k i j A.rotate.rotate B.rotate.rotate ik.symm jk.symm ij).symm,
    W.apart j k i A.rotate B.rotate jk ij.symm ik.symm⟩

theorem Kit.supply (W:Kit t d a b) : Labels 26 (2^(a+2)*13^(b+1)) t :=
  (label_iff (by simp:Fintype.card (Fin t)=t)
    (by decide:Fintype.card Site=26)).mpr W.build

theorem supply (ht:3≤t) (hv:t≤13^b) (large:t+4*(2*t-13^b)≤2^a) :
    Labels 26 (2^a*13^(b+1)) t := by
  have l:2≤a:=by
    by_contra! h
    interval_cases a <;> norm_num at large <;> omega
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le' l
  exact Kit.supply (d:=2*t-13^b) ⟨by omega,large,by omega⟩

open Ridge

theorem threshold (ht:3≤t) (hv:t≤13^b) (tight:13^b<t+6) :
    Labels 26 (2^a*13^(b+1)) t ↔ t+4*(2*t-13^b)≤2^a := by
  refine ⟨fun h=>?_,supply ht hv⟩
  have W:=Glass.bound ht h
  have E:packLoss 13 b t=0:=by
    unfold packLoss
    exact Nat.div_eq_of_lt (by omega)
  simpa only [meetFloor,E,Nat.sub_zero] using W

theorem full (pos:0<b) : Labels 26 (2^a*13^(b+1)) (13^b) ↔ 5*13^b≤2^a := by
  have g:3≤13^b:=le_trans (by decide:3≤13^1) (Nat.pow_le_pow_right (by decide) pos)
  rw [threshold g le_rfl (by omega)];omega

theorem near {p:ℕ} (hp:p.Prime) (big:160≤p) (hv:p+1≤13^b) (tight:13^b<p+7) :
    tau (26*p) (2^a*13^(b+1)*p)=26*(p+1) ↔ p+1+4*(2*(p+1)-13^b)≤2^a := by
  rw [hit_iff hp (q:=13) (by decide) (by decide) big]
  exact threshold (by omega) hv (by omega)

#print axioms supply
#print axioms threshold
#print axioms full
#print axioms near

end Torus.Duplex.Gem
