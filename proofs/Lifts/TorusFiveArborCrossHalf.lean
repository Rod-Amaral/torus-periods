import TorusFiveArborCrossBoth
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

theorem inherited (hm:0<m) (hr:0<r) (co:m.Coprime r) (R:Secure r d)
    (hn:0<n) (H:Cap (m*r) n f) (J:2*(m*r)≤V.card+d):Half r m 2 f V:=by
  have K:Abundant (m*r) 2 d f V:=⟨cap_bound (Nat.mul_pos hm hr) H,by rwa [mul_comm _ 2]⟩
  intro u U t c
  rw [pick_comm]
  let S:=pick m (fun y=>t*y+c) f V
  have B:Slice m f S:=⟨t,c,fun _ T=>(mem_filter.mp T).2⟩
  have Y:r*2≤S.card+d:=(K.reduce hm hr co t c).2
  have T:=R _ _ n hn (on_slice co hn H B) univ
    (by simpa only [card_univ,Fintype.card_coe,mul_comm 2] using Y) u U
  change (pick r u f S).card≤2
  simp only [pick,card_filter] at T ⊢
  rw [←sum_attach]
  exact T

theorem Half.down (H:Half (r*m) n k f V) (co:r.Coprime m) (U:Local r u):
    Half m n k f (pick r u f V):=by
  intro v W
  obtain ⟨w,L,D⟩:=Rigid.merge (f:=f) (V:=V) co U W
  rw [←D]
  exact H w L

theorem Half.total (hm:0<m) (hn:0<n) (A:Half m n k f V):V.card≤m*n*k:=by
  let _:NeZero m:=⟨hm.ne'⟩
  have L (c:ZMod m):(pick m (fun y=>(0:ℤ)+c.val) f V).card≤n*k:=
    bound_sum hn (A _ (fun _ _ _ _ _=>.refl _))
  have D:=sum_le_sum (s:=univ) (fun c _=>L c)
  rw [translate_sum f V (fun _=>0),sum_const,card_univ,ZMod.card,smul_eq_mul,←mul_assoc] at D
  exact D

theorem Half.budget (hr:0<r) (hm:0<m) (hn:0<n) (A:Half (r*m) n k f V)
    (co:r.Coprime m) (U:Local r u) (J:r*(m*n)*k≤V.card+d):
    m*n*k≤(pick r u f V).card+d:=by
  apply lower_bound hr _ (by rwa [←mul_assoc])
  intro c
  exact (A.down co (u:=fun y=>u y+c) (fun j D x y Q=>(U j D x y Q).add_right _)).total hm hn

def loss (p:ℕ):ℕ:=max 1 (p-2)

theorem at_power_loss (hp:p.Prime) (a:ℕ):Safe (p^a) 2 (loss p):=by
  apply (safe_two (Nat.pow_pos hp.pos)).mpr
  constructor
  · intro H
    have B:2∣p^a:=dvd_trans (by decide:2∣4) H
    have E:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow B)
    rw [←E]
    decide
  intro q Q B K
  have E:=(Nat.prime_dvd_prime_iff_eq Q hp).mp (Q.dvd_of_dvd_pow K)
  unfold loss
  omega

end Crossing

end Torus.Projection.Energy.Fill
