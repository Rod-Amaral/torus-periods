import TorusFiveArborLevelFirstPocket
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Silent.strip (odd:2<p) (H:Feasible p (a+1) n z) (S:Silent p a D z):
    ∃n' w,n'+D=n ∧ Feasible p (a+1) n' w ∧
      ∀x<p^(a+1),∀y<p^(a+1),z y-z x=(p:ℤ)^D*(w y-w x):=by
  induction D generalizing z n with
  | zero=>exact ⟨n,z,rfl,H,fun _ _ _ _=>by rw [pow_zero,one_mul]⟩
  | succ D ih=>
    have Q:Quiet p (a+1) z:=fun x hx r R=>S x hx 0 (Nat.succ_pos _) r (mem_units.mp R)
    have:=H.high_odd odd
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have T:Silent p a D (Torus.Tree.cut p (a+1) z):=by
      intro x hx d hd r N
      rw [←shift_load H.lip Q d r hx]
      exact S x hx _ (by omega) r N
    obtain ⟨l,w,h,B,U⟩:=ih (H.cut Q) T
    refine ⟨l,w,by omega,B,?_⟩
    intro x hx y hy
    rw [cut_diff H.lip Q hx hy,U x hx y hy,pow_succ',mul_assoc]

theorem Pocket.flatten (odd:2<p) (H:Feasible p (a+1) n z) (S:Pocket p D k a z):
    ∃u<p^k,∃n' w,n'+(D+k)=n ∧ Feasible p (a-k+1) n' w ∧
      ∀x<p^(a-k+1),∀y<p^(a-k+1),
        z (u+p^k*y)-z (u+p^k*x)=(p:ℤ)^(D+k)*(w y-w x):=by
  induction S generalizing n with
  | @found a z Q=>
    obtain ⟨l,w,h,B,E⟩:=Q.strip odd H
    exact ⟨0,by simp,l,w,h,B,by simpa using E⟩
  | @step k a z i S ih=>
    have:=H.high_odd odd
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨u,hu,l,w,h,B,E⟩:=ih (H.restrict i)
    simp only [Nat.succ_sub_succ_eq_sub]
    refine ⟨put i u,put_lt i hu,l,w,by omega,B,?_⟩
    intro x hx y hy
    have X (v:ℕ):put i u+p^(k+1)*v=put i (u+p^k*v):=by
      unfold put;rw [pow_succ'];ring
    rw [X,X,dy H.lip,E x hx y hy,Nat.add_succ,pow_succ',mul_assoc]

theorem earlyZoom (odd:2<p) (H:Feasible p (a+k+2) n z)
    (P:Prefix p (a+k+2) t z) (v:¬Prefix p (a+k+2) (t+1) z)
    (kt:k≤t) (det:DecidedBy p (a+k+2) (k+1) (t+1) z):
    ∃u<p^(k+1),∃n' w,n'+(t+1+(k+1))=n ∧ Feasible p (a+1) n' w ∧
      ∀x<p^(a+1),∀y<p^(a+1),
        z (u+p^(k+1)*y)-z (u+p^(k+1)*x)=(p:ℤ)^(t+1+(k+1))*(w y-w x):=by
  have E:=(earlyPocket H P v kt det).flatten odd H
  rwa [show a+k+1-(k+1)=a by omega] at E

/-- If only b input digits are needed, all d+1 output digits can still be removed
    in addition to the b digits removed by restriction. -/
theorem earlyCost (odd:2<p) (ha:0<a) (hb:0<b) (bd:b≤d+1)
    (H:Feasible p (a+b) n z) (P:Prefix p (a+b) d z) (v:¬Prefix p (a+b) (d+1) z)
    (det:DecidedBy p (a+b) b (d+1) z):
    heightIndex p a+d+1+b≤n:=by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [show a.succ+b.succ=a+b+2 by omega] at H P v det
  obtain ⟨_,_,l,w,E,B,_⟩:=earlyZoom odd H P v (by omega:b≤d) det
  have K:=(feasible_iff (show 0<a+1 by omega) (B.high_odd odd).le).mp ⟨w,B⟩
  rw [Nat.succ_eq_add_one a]
  omega

theorem noEarly (odd:2<p) (ha:1<a) (hb:0<b) (bd:b≤d)
    (H:Feasible p (a+b) n z) (P:Prefix p (a+b) d z) (v:¬Prefix p (a+b) (d+1) z)
    (small:n≤2*(a+b)+1):¬DecidedBy p (a+b) b (d+1) z:=by
  intro det
  have:=earlyCost odd (by omega) hb (by omega) H P v det
  have:=odd_index ha odd
  omega

#print axioms earlyZoom
#print axioms earlyCost
#print axioms noEarly

theorem firstZoom (odd:2<p) (H:Feasible p (a+t+2) n z)
    (P:Prefix p (a+t+2) t z) (v:¬Prefix p (a+t+2) (t+1) z):
    ∃u<p^(t+1),∃n' w,n'+2*(t+1)=n ∧ Feasible p (a+1) n' w ∧
      ∀x<p^(a+1),∀y<p^(a+1),
        z (u+p^(t+1)*y)-z (u+p^(t+1)*x)=(p:ℤ)^(2*(t+1))*(w y-w x):=by
  have E:=(firstPocket H P v).flatten odd H
  rwa [show a+t+1-(t+1)=a by omega,←two_mul] at E

theorem firstCost (odd:2<p) (H:Feasible p (a+t+2) n z)
    (P:Prefix p (a+t+2) t z) (v:¬Prefix p (a+t+2) (t+1) z):
    heightIndex p (a+1)+2*(t+1)≤n:=by
  obtain ⟨_,_,l,w,E,B,_⟩:=firstZoom odd H P v
  have K:=(feasible_iff (show 0<a+1 by omega) (B.high_odd odd).le).mp ⟨w,B⟩
  omega

#print axioms firstZoom
#print axioms firstCost

end Depth

end Torus.Pencil.Arbor
