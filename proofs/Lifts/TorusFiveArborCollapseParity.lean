import TorusFiveArborCollapseGap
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

theorem cut (hp:p.Prime) (hn:0<n) (D:p∣n):
    0<n/p ∧ (n/p).factorization p+1=n.factorization p:=by
  obtain ⟨r,rfl⟩:=D
  have K:0<r:=Nat.pos_of_ne_zero (by intro Z;rw [Z,mul_zero] at hn;omega)
  rw [Nat.mul_div_cancel_left _ hp.pos,Nat.factorization_mul hp.ne_zero K.ne',
    add_apply,Nat.Prime.factorization_self hp,add_comm]
  exact ⟨K,rfl⟩

theorem separate_digit (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (hm:0<m) (co:m.Coprime (p^a)) (hn:0<n)
    (H:Cap (m*p^a) n f) (J:2*(m*p^a)≤V.card+d)
    (L:n.factorization p+(if p=2 then 1 else 0)≤2*a)
    (U:Local (m*p^a) u) (I:i∈pick (m*p^a) u f V) (K:j∈pick (m*p^a) u f V)
    (E:Near.digit p f i=Near.digit p f j):i=j:=by
  rw [pick_mul co (u:=u) (v:=u) (fun _=>.refl _) (fun _=>.refl _)] at I K
  by_contra N
  obtain ⟨Y,T⟩:=cost_pair hp ha D hm co hn H J (U.restrict (dvd_mul_right _ _))
    (U.restrict (dvd_mul_left _ _)) I K N E
  obtain ⟨X,Z⟩:=cut hp hn Y
  have:=gap hp ha X (by split_ifs at * <;>omega)
  omega

theorem parity (ha:2≤a) (D:d<edge 2 a)
    (hm:0<m) (co:m.Coprime 2) (hn:0<n)
    (H:Cap (m*2^a) n f) (J:2*(m*2^a)≤V.card+d)
    (L:n.factorization 2+1≤2*a):
    Thin (m*2^a) f (V.filter fun i=>Near.digit 2 f i=0) ∧
    Thin (m*2^a) f (V.filter fun i=>Near.digit 2 f i≠0):=by
  have B {w:ℤ→ℤ} (W:Local (m*2^a) w) {S:Finset ι} (R:S⊆V)
      (Y:∀i∈S,∀j∈S,Near.digit 2 f i=Near.digit 2 f j):
      (pick (m*2^a) w f S).card≤1:=by
    apply card_le_one.mpr
    intro i I j K
    have X:pick (m*2^a) w f S⊆pick (m*2^a) w f V:=filter_subset_filter _ R
    exact separate_digit Nat.prime_two ha D hm (co.pow_right a) hn H J L W (X I) (X K)
      (Y _ (mem_filter.mp I).1 _ (mem_filter.mp K).1)
  constructor
  · intro w W
    exact B W (filter_subset _ _) (fun _ I _ K=>(mem_filter.mp I).2.trans (mem_filter.mp K).2.symm)
  intro w W
  apply B W (filter_subset _ _)
  have Z (x:ZMod 2):x≠0 → x=1:=by revert x;decide
  exact fun _ I _ K=>(Z _ (mem_filter.mp I).2).trans (Z _ (mem_filter.mp K).2).symm

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
