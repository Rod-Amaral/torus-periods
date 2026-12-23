import TorusFiveArborCollapseCross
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

def Protected (m n d:ℕ):Prop:=
  ∀(ι:Type) (f:ι→Point),Cap m n f → ∀V:Finset ι,2*m≤V.card+d →
    ∀u,Local m u → (pick m u f V).card≤2

theorem inherited (hm:0<m) (hr:0<r) (co:m.Coprime r) (R:Protected r n d)
    (hn:0<n) (H:Cap (m*r) n f) (J:2*(m*r)≤V.card+d):Half r m 2 f V:=by
  have K:Abundant (m*r) 2 d f V:=⟨cap_bound (Nat.mul_pos hm hr) H,by rwa [mul_comm _ 2]⟩
  intro u U t c
  rw [pick_comm]
  let S:=pick m (fun y=>t*y+c) f V
  have B:Slice m f S:=⟨t,c,fun _ T=>(mem_filter.mp T).2⟩
  have Y:r*2≤S.card+d:=(K.reduce hm hr co t c).2
  have T:=R _ _ (on_slice co hn H B) univ
    (by simpa only [card_univ,Fintype.card_coe,mul_comm 2] using Y) u U
  change (pick r u f S).card≤2
  simp only [pick,card_filter] at T ⊢
  rw [←sum_attach]
  exact T

def allowance (n d p a:ℕ):=if p^a=2 then d+1 else price n p a

theorem guard (hp:p.Prime) (ha:0<a) (D:p^a=2 ∨ d<edge p a)
    (hm:0<m) (co:m.Coprime (p^a)) (hn:0<n)
    (H:Cap (m*p^a) n f) (J:2*(m*p^a)≤V.card+d):Guard m (p^a) (allowance n d p a) f V:=by
  unfold allowance
  split
  next E=>rw [E];exact basic ((Fill.binary 2 d).safe (by decide))
  exact price_guard hp ha D hm co hn H J

theorem product (hp:p.Prime) (hq:q.Prime) (ha:0<a) (hb:0<b) (hr:0<r) (hn:0<n)
    (C:r.Coprime (p^a)) (D:r.Coprime (q^b)) (M:(p^a).Coprime (q^b))
    (P:p^a=2 ∨ d<edge p a) (Q:q^b=2 ∨ d<edge q b)
    (L:d<allowance n d p a+allowance n d q b)
    (A:Protected (r*p^a) n d) (E:Protected (r*q^b) n d):
    Protected (r*(p^a*q^b)) n d:=by
  intro ι f B V T u U
  have W:=Nat.pow_pos hp.pos (n:=a)
  have Y:=Nat.pow_pos hq.pos (n:=b)
  have J:r*(p^a*q^b)*2≤V.card+d:=by rwa [mul_comm _ 2]
  have F:r*(p^a*q^b)=q^b*(r*p^a):=by ring
  have G:r*(p^a*q^b)=p^a*(r*q^b):=by ring
  have X:Guard (r*q^b) (p^a) (allowance n d p a) f V:=by
    rw [mul_comm (p^a),←mul_assoc r] at B T
    exact guard hp ha P (Nat.mul_pos hr Y) (C.mul_left M.symm) hn B T
  have Z:Guard (r*p^a) (q^b) (allowance n d q b) f V:=by
    rw [←mul_assoc r] at B T
    exact guard hq hb Q (Nat.mul_pos hr W) (D.mul_left M) hn B T
  apply limits hp hq hr C D M X Z L _ _ U J
  · rw [F] at B T
    exact inherited Y (Nat.mul_pos hr W) (D.symm.mul_right M.symm) A hn B T
  rw [G] at B T
  exact inherited W (Nat.mul_pos hr Y) (C.symm.mul_right M) E hn B T

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
