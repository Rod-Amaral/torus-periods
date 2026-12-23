import TorusFiveArborTransversalOdd
namespace Torus.Pencil.Arbor.Depth.Transversal
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Shear

theorem unique_end (H:Free p m (p^n) z) (X:x<p^m)
    (Q:(t:ZMod p)≠0 ∨ n≤m+(d+1)):
    (∑y∈range (p^m),if partner p m d t z x y then 1 else 0 : ℕ)≤1:=by
  rcases Q with Q|Q
  · exact Torus.Pencil.unique H X Q
  rw [←card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,xi,fi⟩:=mem_filter.mp hi
  obtain ⟨hj,xj,fj⟩:=mem_filter.mp hj
  by_contra K
  apply H x X i (mem_range.mp hi) j (mem_range.mp hj) xi xj K
  have line {w:ℕ} (fw:fits p m d t ((w:ℤ)-x) (z w-z x)):
      (p:ℤ)*z w-p*z x ≡ ((w:ℤ)-x)*((p:ℤ)^(d+1)*t) [ZMOD (p^n:ℕ)]:=by
    rw [Nat.cast_pow]
    apply Int.ModEq.of_dvd (pow_dvd_pow _ (show n≤m+d+1 by omega))
    rw [pow_succ' _ (m+d),←mul_sub,
      show ((w:ℤ)-x)*((p:ℤ)^(d+1)*t)=p*(p^d*t*((w:ℤ)-x)) by ring]
    exact Int.ModEq.mul_left' fw
  exact ⟨(i:ℤ)-x,(j:ℤ)-x,1,(p:ℤ)^(d+1)*t,by simp [pt],line fi,by simp [pt],line fj⟩

theorem filled {ρ:ZMod p} (H:Free p (a+1) (p^n) z) (X:x<p^(a+1))
    (Q:ρ≠0 ∨ n≤a+1+(d+1))
    (K:p^a≤load (a+1) d ρ z x)
    (T:t<p^(a+1)) (R:(t:ZMod p)=ρ):
    (∑y∈range (p^(a+1)),if partner p (a+1) d t z x y then 1 else 0 : ℕ)=1:=by
  let c (u:ℕ):=∑y∈range (p^(a+1)),if partner p (a+1) d (put ρ u) z x y then 1 else 0
  have L (u:ℕ) (_:u∈range (p^a)):c u≤1:=unique_end H X (by rw [put_cast];exact Q)
  have M:∑u∈range (p^a),c u=∑_∈range (p^a),1:=by
    refine le_antisymm (sum_le_sum L) ?_
    rw [sum_const,card_range,smul_eq_mul,mul_one]
    apply K.trans
    unfold c load
    rw [sum_comm (s:=range (p^a))]
    exact sum_le_sum (fun y Y=>charged X (mem_range.mp Y) d ρ z)
  have E:=(sum_eq_sum_iff_of_le L).mp M (t/p)
    (mem_range.mpr (by rw [Nat.div_lt_iff_lt_mul (prime p).pos,←pow_succ];exact T))
  unfold c at E
  rwa [←R,put_self] at E
end Torus.Pencil.Arbor.Depth.Transversal
