import TorusFiveArborCollapseScale
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

theorem factor (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (_hn:0<n) (H:Cap (p^a) n (fun i:V=>f i)) (J:p^a*2≤V.card+d)
    (I:i∈V) (K:j∈V) (N:i≠j) (E:Near.digit p f i=Near.digit p f j)
    (P:Pass (p^a) t c (f i)) (Q:Pass (p^a) t c (f j)):
    p∣n ∧ V.card≤tau (p^a) (n/p):=by
  have A:Bound (p^a) 2 f V:=by
    intro x y
    apply le_trans _ (Near.fromCap (Nat.pow_pos hp.pos) H x y)
    rw [pick]
    simp only [card_filter]
    rw [←sum_attach]
    rfl
  have R:=equal_all hp ha D A J I K N E P Q
  have L:p∣n:=divides hp H (V:=univ) (by
    rw [card_univ,Fintype.card_coe];exact large hp ha D J)
  refine ⟨L,le_tau (Nat.pow_pos hp.pos) (scale_down ?_ I R)⟩
  rwa [Nat.mul_div_cancel' L]

def collision (p a:ℕ) (f:ι→Point) (S:Finset ι):Prop:=
  ∃i∈S,∃j∈S,i≠j ∧ Near.digit p f i=Near.digit p f j ∧
    ∃t c,Pass (p^a) t c (f i) ∧ Pass (p^a) t c (f j)

theorem slice (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (hm:0<m) (co:m.Coprime (p^a)) (hn:0<n)
    (H:Cap (m*p^a) n f) (J:2*(m*p^a)≤V.card+d)
    (C:collision p a f (pick m (fun y=>t*y+c) f V)):
    p∣n ∧ (pick m (fun y=>t*y+c) f V).card≤tau (p^a) (n/p):=by
  have A:Abundant (m*p^a) 2 d f V:=⟨cap_bound (Nat.mul_pos hm (Nat.pow_pos hp.pos)) H,
    by rwa [mul_comm _ 2]⟩
  have S:Slice m f (pick m (fun y=>t*y+c) f V):=⟨t,c,fun _ I=>(mem_filter.mp I).2⟩
  obtain ⟨i,I,j,K,N,E,x,y,P,Q⟩:=C
  exact factor hp ha D hn (on_slice co hn H S) (A.reduce hm (Nat.pow_pos hp.pos) co t c).2
    I K N E P Q

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
